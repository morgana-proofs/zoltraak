//! RCS programs proved by Flock.
//!
//! Each component becomes one Flock gate type and each instance one row.
//! Calls, RAM states and read-once cells are tuples on Flock's bus: `left`
//! ports send and `right` ports receive. The verifier's own tuples (the entry
//! call, the initial and final memory, the read-once cells) are rows of two
//! unconstrained boundary gates whose cells are wired to public words.
//!
//! The proof is Flock's circuit proof: its zerocheck and lincheck for the
//! rows, its grand product for the bus, and one Ligerito opening. Field
//! elements, the transcript and the commitment are all Flock's.
mod keccak;
mod lower;

use crate::description::{Component, Program, Relation, Statement};
use crate::{Error, Result};
use flock_prover::{
    challenger::FsChallenger,
    circuit::{
        Cell, Circuit,
        boolean::BooleanGate,
        bus::{Bus, BusDirection, BusPort, BusTerm},
    },
    field::F128,
    lincheck::LincheckCircuit,
    merkle::HashKind,
    pcs::{
        Commitment, PcsParams,
        ligerito::{LigeritoProfile, embedded_initial_k_or_default},
    },
    prover::UnionSlotProverInput,
    schedule::Registry,
    union::UnionInstance,
};
use lower::{Shape, Term};
use serde::{Deserialize, Serialize};
use std::cmp::Reverse;
use std::collections::HashMap;
use std::sync::{Arc, Mutex};

#[cfg(not(target_arch = "aarch64"))]
use flock_prover::{
    proof::R1csProofCircuitMerged as CircuitProof,
    prover::prove_fast_ligerito_union_circuit as prove_circuit,
    verifier::verify_ligerito_union_circuit as verify_circuit,
};
#[cfg(target_arch = "aarch64")]
use flock_prover::{
    proof::R1csProofCircuitMergedAg as CircuitProof,
    prover::prove_fast_ligerito_union_circuit_ag as prove_circuit,
    verifier::verify_ligerito_union_circuit_ag as verify_circuit,
};

const DOMAIN: &[u8] = b"rcs-flock-v1";
const MIN_ADDRESS_BITS: usize = flock_prover::union::MIN_DENSE_M;

/// Tuple tags, as in the tiled protocol.
const CALL: u64 = 0;
const RAM: u64 = 1;
const READ_ONCE: u64 = 2;

#[derive(Clone, Serialize, Deserialize)]
pub struct Proof {
    pub commitment: Commitment,
    pub proof: CircuitProof,
    /// The last access time of each RAM cell.
    pub final_times: Vec<u32>,
}

impl Proof {
    pub fn to_bytes(&self) -> Vec<u8> {
        bincode::serialize(self).expect("proof encoding")
    }
    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        bincode::deserialize(bytes).map_err(reject)
    }
    pub fn size(&self) -> usize {
        bincode::serialized_size(self).map_or(0, |n| n as usize)
    }
}

/// Everything that depends on the row capacity `2^nu` but not on the counts.
struct Capacity {
    registry: Registry,
    /// Gates in declaration order: the components, then the two boundaries.
    gates: Vec<BooleanGate>,
    /// Registry slot of each declared gate.
    slot: Vec<usize>,
    /// First cell-slot of each declared gate.
    cell: Vec<usize>,
    cells: usize,
}

/// The Flock statement of one execution.
struct Instance {
    capacity: Arc<Capacity>,
    /// Row counts by registry slot.
    counts: Vec<usize>,
    circuit: Circuit,
    public: Vec<F128>,
}

pub struct Flock {
    entry: u32,
    shapes: Vec<Shape>,
    boundary: (flock_prover::circuit::boolean::BooleanCircuit, Vec<String>),
    /// Coordinates per tuple.
    width: usize,
    capacities: Mutex<HashMap<usize, Arc<Capacity>>>,
}

fn word((lo, hi): (u64, u64)) -> F128 {
    F128::new(lo, hi)
}

fn reject<E: std::fmt::Debug>(e: E) -> Error {
    Error::Description(format!("Flock: {e:?}"))
}

/// Pack tuple words into coordinates, low word first.
fn coordinates(tuple: &[u64], width: usize) -> Result<Vec<F128>> {
    if tuple.len() > 2 * width {
        return Err(Error::Statement("tuple wider than every port"));
    }
    Ok((0..width)
        .map(|k| {
            let at = |i: usize| tuple.get(i).copied().unwrap_or(0);
            F128::new(at(2 * k), at(2 * k + 1))
        })
        .collect())
}

impl Flock {
    pub fn new(program: &Program) -> Result<Self> {
        program.validate()?;
        let shapes = program
            .components
            .iter()
            .enumerate()
            .map(|(id, c)| Self::shape(id, c))
            .collect::<Result<Vec<_>>>()?;
        let width = shapes
            .iter()
            .flat_map(|s| s.left.iter().chain(&s.right))
            .map(Vec::len)
            .max()
            .unwrap_or(1)
            .max(1);
        Ok(Self {
            entry: program.entry,
            shapes,
            boundary: lower::boundary(width),
            width,
            capacities: Mutex::default(),
        })
    }

    fn shape(id: usize, component: &Component) -> Result<Shape> {
        match component.relation {
            Relation::R1cs { .. } => lower::lower(component),
            // Validation fixed the port to the ordinary permutation call.
            Relation::Keccak => Ok(keccak::shape(id)),
            _ => Err(Error::Description(
                "the Flock backend proves Boolean R1CS and Keccak components".into(),
            )),
        }
    }

    fn capacity(&self, nu: usize) -> Result<Arc<Capacity>> {
        if let Some(c) = self.capacities.lock().unwrap().get(&nu) {
            return Ok(c.clone());
        }
        let mut gates = Vec::with_capacity(self.shapes.len() + 2);
        for (id, s) in self.shapes.iter().enumerate() {
            fn names(v: &[String]) -> Vec<&str> {
                v.iter().map(String::as_str).collect()
            }
            gates.push(
                BooleanGate::new(
                    &format!("rcs.{id}"),
                    &s.circuit,
                    &names(&s.input_names),
                    &names(&s.output_names),
                    nu,
                )
                .map_err(reject)?
                .with_zeroed_linear_words(),
            );
        }
        for side in ["left", "right"] {
            let names: Vec<&str> = self.boundary.1.iter().map(String::as_str).collect();
            gates.push(
                BooleanGate::new(
                    &format!("rcs.boundary.{side}"),
                    &self.boundary.0,
                    &names,
                    &[],
                    nu,
                )
                .map_err(reject)?
                .with_zeroed_linear_words(),
            );
        }
        // The registry sorts its types by block size, largest first and stably.
        use flock_prover::circuit::builder::GateType;
        let mut order: Vec<usize> = (0..gates.len()).collect();
        order.sort_by_key(|&i| Reverse(gates[i].k_log()));
        let tables: Vec<_> = order.iter().map(|&i| gates[i].table()).collect();
        let io: Vec<usize> = tables.iter().map(|t| t.io_schema.len()).collect();
        let registry = Registry::new(tables, nu);
        let (mut slot, mut cell) = (vec![0; gates.len()], vec![0; gates.len()]);
        let mut cells = 0;
        for (index, &declared) in order.iter().enumerate() {
            if registry.types()[index].k_log != gates[declared].k_log() {
                return Err(Error::Description("Flock registry order".into()));
            }
            slot[declared] = index;
            cell[declared] = cells;
            cells += io[index];
        }
        let capacity = Arc::new(Capacity {
            registry,
            gates,
            slot,
            cell,
            cells,
        });
        self.capacities.lock().unwrap().insert(nu, capacity.clone());
        Ok(capacity)
    }

    /// The verifier's tuples: those it sends and those it receives.
    fn boundary_tuples(
        &self,
        statement: &Statement,
        final_times: &[u32],
    ) -> Result<[Vec<Vec<F128>>; 2]> {
        if statement.counts.len() != self.shapes.len() {
            return Err(Error::Statement("component counts"));
        }
        if final_times.len() != statement.initial_ram.len()
            || !(statement.final_ram.is_empty()
                || statement.final_ram.len() == statement.initial_ram.len())
        {
            return Err(Error::Statement("memory dimensions"));
        }
        let tuple = |tag: u64, key: u64, values: &[u64]| {
            let words: Vec<u64> = [tag, key]
                .into_iter()
                .chain(values.iter().copied())
                .collect();
            coordinates(&words, self.width)
        };
        let mut sent = vec![tuple(CALL, self.entry.into(), &statement.public_input)?];
        let mut received = Vec::new();
        for (address, initial) in statement.initial_ram.iter().enumerate() {
            sent.push(tuple(RAM, address as u64, initial)?);
            let zeros = vec![0; initial.len()];
            let last = statement.final_ram.get(address).unwrap_or(&zeros);
            let key = address as u64 | u64::from(final_times[address]) << 32;
            received.push(tuple(RAM, key, last)?);
        }
        for (address, value) in statement.read_once.iter().enumerate() {
            sent.push(tuple(READ_ONCE, address as u64, value)?);
        }
        Ok([sent, received])
    }

    fn nu(counts: &[usize]) -> usize {
        let most = counts.iter().copied().max().unwrap_or(1).max(8);
        most.next_power_of_two().trailing_zeros() as usize
    }

    /// The Flock statement: counts by registry slot, the circuit and its public words.
    fn instance(&self, statement: &Statement, final_times: &[u32]) -> Result<Instance> {
        let boundary = self.boundary_tuples(statement, final_times)?;
        let declared: Vec<usize> = statement
            .counts
            .iter()
            .map(|&n| n as usize)
            .chain(boundary.iter().map(Vec::len))
            .collect();
        // Flock commits at least 2^22 bits, so the address space must hold them.
        let mut capacity = self.capacity(Self::nu(&declared))?;
        let short = MIN_ADDRESS_BITS.saturating_sub(capacity.registry.m_total());
        if short > 0 {
            capacity = self.capacity(capacity.registry.nu() + short)?;
        }
        let nu = capacity.registry.nu();
        let mut counts = vec![0; declared.len()];
        for (gate, &n) in declared.iter().enumerate() {
            counts[capacity.slot[gate]] = n;
        }
        // Public word `p` is the cell `(cells + (p >> nu), p mod 2^nu)`.
        let public: Vec<F128> = boundary.iter().flatten().flatten().copied().collect();
        let mut wires = Vec::with_capacity(public.len());
        let mut p = 0;
        for (side, tuples) in boundary.iter().enumerate() {
            let base = capacity.cell[self.shapes.len() + side];
            for row in 0..tuples.len() {
                for k in 0..self.width {
                    wires.push(vec![
                        Cell::new(base + k, row),
                        Cell::new(capacity.cells + (p >> nu), p & ((1 << nu) - 1)),
                    ]);
                    p += 1;
                }
            }
        }
        let term = |gate: usize, t: &Term| BusTerm {
            word: t.word.map(|w| capacity.cell[gate] + w),
            constant: word(t.constant),
            row: None,
        };
        let mut ports = Vec::new();
        for (gate, shape) in self.shapes.iter().enumerate() {
            for (dir, tuples) in [
                (BusDirection::Send, &shape.left),
                (BusDirection::Recv, &shape.right),
            ] {
                for tuple in tuples {
                    let mut terms: Vec<BusTerm> = tuple.iter().map(|t| term(gate, t)).collect();
                    terms.resize(
                        self.width,
                        BusTerm {
                            word: None,
                            constant: F128::ZERO,
                            row: None,
                        },
                    );
                    ports.push(BusPort {
                        ty: capacity.slot[gate],
                        dir,
                        terms,
                    });
                }
            }
        }
        for (side, dir) in [BusDirection::Send, BusDirection::Recv]
            .into_iter()
            .enumerate()
        {
            let gate = self.shapes.len() + side;
            ports.push(BusPort {
                ty: capacity.slot[gate],
                dir,
                terms: (0..self.width)
                    .map(|k| BusTerm::word(capacity.cell[gate] + k))
                    .collect(),
            });
        }
        let circuit = Circuit::new(&capacity.registry, counts.clone(), public.len(), wires)
            .map_err(reject)?
            .with_unwired_pruned()
            .with_public_columns_opened()
            .with_bus(Bus {
                width: self.width,
                ports,
            })
            .map_err(reject)?;
        Ok(Instance {
            capacity,
            counts,
            circuit,
            public,
        })
    }

    fn pcs(union: &UnionInstance<'_>) -> PcsParams {
        let profile = LigeritoProfile::Fast;
        let log_batch_size = embedded_initial_k_or_default(union.dense_m(), profile);
        PcsParams {
            m: union.dense_m(),
            log_inv_rate: 1,
            log_batch_size,
            profile,
            num_lanes: union.commit_lanes(log_batch_size),
            merkle_hash: HashKind::Blake3,
        }
    }

    /// `frames[c]` holds one witness frame per instance of component `c`.
    pub fn prove(
        &self,
        statement: &Statement,
        frames: &[Vec<Vec<u64>>],
        final_times: Vec<u32>,
    ) -> Result<Proof> {
        if frames.len() != self.shapes.len()
            || statement.counts.len() != self.shapes.len()
            || frames
                .iter()
                .zip(&statement.counts)
                .any(|(f, &n)| f.len() != n as usize)
        {
            return Err(Error::Statement("frames disagree with the counts"));
        }
        if frames
            .iter()
            .zip(&self.shapes)
            .any(|(f, shape)| f.iter().any(|frame| frame.len() != shape.frame_words))
        {
            return Err(Error::Statement("witness frame length"));
        }
        let Instance {
            capacity,
            counts,
            circuit,
            public,
        } = self.instance(statement, &final_times)?;
        let boundary = self.boundary_tuples(statement, &final_times)?;
        let mut rows: Vec<Vec<Box<[F128]>>> = self
            .shapes
            .iter()
            .zip(frames)
            .map(|(shape, frames)| {
                frames
                    .iter()
                    .map(|frame| shape.inputs.iter().map(|w| word(w.read(frame))).collect())
                    .collect()
            })
            .collect();
        rows.extend(
            boundary
                .into_iter()
                .map(|tuples| tuples.into_iter().map(Vec::into_boxed_slice).collect()),
        );
        let mut by_slot: Vec<(usize, UnionSlotProverInput<'_>)> = capacity
            .gates
            .iter()
            .zip(&rows)
            .enumerate()
            .map(|(gate, (g, rows))| {
                (
                    capacity.slot[gate],
                    UnionSlotProverInput::in_place(
                        move |dst| g.pack_into(rows, dst),
                        g.r1cs().csc_lincheck_circuit(),
                    ),
                )
            })
            .collect();
        by_slot.sort_by_key(|&(slot, _)| slot);
        let union = UnionInstance::new(&capacity.registry, counts);
        let slots = by_slot.into_iter().map(|(_, input)| input).collect();
        // Flock's witness packer panics on a row that breaks an assertion.
        let proved = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut challenger = FsChallenger::new(DOMAIN);
            prove_circuit(
                &union,
                &circuit,
                &public,
                &Self::pcs(&union),
                slots,
                Vec::new(),
                &mut challenger,
            )
        }));
        let Ok((proof, commitment, _)) = proved else {
            return Err(Error::Statement(
                "the witness breaks a component constraint",
            ));
        };
        Ok(Proof {
            commitment,
            proof,
            final_times,
        })
    }

    pub fn verify(&self, statement: &Statement, proof: &Proof) -> Result<()> {
        let Instance {
            capacity,
            counts,
            circuit,
            public,
        } = self.instance(statement, &proof.final_times)?;
        let mut circuits: Vec<(usize, &dyn LincheckCircuit)> = capacity
            .gates
            .iter()
            .enumerate()
            .map(|(gate, g)| (capacity.slot[gate], g.r1cs().csc_lincheck_circuit() as _))
            .collect();
        circuits.sort_by_key(|&(slot, _)| slot);
        let circuits: Vec<&dyn LincheckCircuit> = circuits.into_iter().map(|(_, c)| c).collect();
        let union = UnionInstance::new(&capacity.registry, counts);
        let mut challenger = FsChallenger::new(DOMAIN);
        verify_circuit(
            &union,
            &circuit,
            &public,
            &circuits,
            &proof.commitment,
            &proof.proof,
            &Self::pcs(&union),
            &mut challenger,
        )
        .map(|_| ())
        .map_err(|_| Error::Reduction("Flock circuit"))
    }
}
