//! Optimized Flock checks sharing A with the native RCS and PCS reductions.

#[cfg(feature = "prover")]
mod input;
pub(crate) mod reduction;
mod arithmetic;
mod witness;
#[cfg(feature = "prover")]
pub(crate) use witness::{PackedComponent, PackedWitness};

use bincode::Options;
use flock_core::challenger::{Challenger, FsChallenger};
use flock_core::checks;
use flock_core::field::F128;
use flock_core::lincheck::LincheckCircuit;
use flock_core::proof::BooleanPiopProof;

use crate::description::{AffineBit, Component};
use crate::{E, Error, Program, Result, Statement};

struct Checks {
    constant: usize,
    k_log: usize,
}

/// Count-independent dimensions and constant-wire locations, prepared once per program.
pub(crate) struct PreparedChecks {
    checks: Vec<std::result::Result<Checks, &'static str>>,
    pool: std::sync::OnceLock<rayon::ThreadPool>,
}

impl PreparedChecks {
    pub(crate) fn new(program: &Program) -> Self {
        Self {
            checks: program.components.iter().map(Checks::new).collect(),
            pool: std::sync::OnceLock::new(),
        }
    }

    fn pool(&self, workers: usize) -> &rayon::ThreadPool {
        self.pool.get_or_init(|| {
            rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .thread_name(|i| format!("rcs-flock-{i}"))
                .build()
                .expect("create Flock workers")
        })
    }

    fn component(&self, index: usize) -> Result<&Checks> {
        self.checks[index]
            .as_ref()
            .map_err(|&name| Error::Reduction(name))
    }
}

fn require(ok: bool, name: &'static str) -> std::result::Result<(), &'static str> {
    if ok { Ok(()) } else { Err(name) }
}

fn identity(row: &AffineBit, index: usize) -> bool {
    !row.constant && row.terms == [index as u32]
}

impl Checks {
    fn new(component: &Component) -> std::result::Result<Self, &'static str> {
        let bits = component.witness_words as usize * 64;
        if component.relation == crate::description::LocalRelation::KeccakF1600 {
            require(
                bits == crate::programs::keccak_flock::WORDS * 64
                    && component.initial.is_empty()
                    && component.layers.is_empty()
                    && component.residual.is_empty(),
                "Flock compact Keccak geometry",
            )?;
            return Ok(Self {
                constant: flock_core::keccak::Z_CONST,
                k_log: flock_core::keccak::K_LOG,
            });
        }
        require(
            component.initial.len() == bits
                && component
                    .initial
                    .iter()
                    .enumerate()
                    .all(|(i, row)| identity(row, i))
                && component.layers.len() == 1,
            "Flock flat component",
        )?;
        let layer = &component.layers[0];
        require(
            layer.left.len() == bits
                && layer
                    .add
                    .iter()
                    .enumerate()
                    .all(|(i, row)| identity(row, i))
                && component.residual.len() == bits
                && component
                    .residual
                    .iter()
                    .enumerate()
                    .all(|(i, row)| identity(row, i)),
            "Flock identity C",
        )?;
        let constant = layer
            .left
            .iter()
            .zip(&layer.right)
            .position(|(a, b)| a.constant && a.terms.is_empty() && b.constant && b.terms.is_empty())
            .ok_or("Flock constant-one wire")?;
        let k = bits.next_power_of_two().max(128);
        let k_log = k.ilog2() as usize;
        Ok(Self { constant, k_log })
    }

    fn circuit<'a>(&self, component: &'a Component) -> ComponentCircuit<'a> {
        if component.relation == crate::description::LocalRelation::KeccakF1600 {
            return ComponentCircuit::Keccak;
        }
        ComponentCircuit::Quadratic(QuadraticCircuit {
            layer: &component.layers[0],
            constant: self.constant,
            k: 1 << self.k_log,
        })
    }
}

/// Lincheck reads the component's existing wiring, with no copied matrices.
enum ComponentCircuit<'a> {
    Quadratic(QuadraticCircuit<'a>),
    Keccak,
}

impl ComponentCircuit<'_> {
    fn inner(&self) -> &dyn LincheckCircuit {
        match self {
            Self::Quadratic(c) => c,
            Self::Keccak => &crate::programs::keccak_flock::Circuit,
        }
    }
}

impl LincheckCircuit for ComponentCircuit<'_> {
    fn n_cols(&self) -> usize {
        self.inner().n_cols()
    }
    fn const_pin_col(&self) -> Option<usize> {
        self.inner().const_pin_col()
    }
    fn fold_alpha_batched(&self, alpha: F128, weights: &[F128]) -> Vec<F128> {
        self.inner().fold_alpha_batched(alpha, weights)
    }
    fn fold_split(&self, weights: &[F128]) -> (Vec<F128>, Vec<F128>) {
        self.inner().fold_split(weights)
    }
}

struct QuadraticCircuit<'a> {
    layer: &'a crate::description::Layer,
    constant: usize,
    k: usize,
}

impl QuadraticCircuit<'_> {
    fn scatter(&self, rows: &[AffineBit], weights: &[F128], scale: F128, out: &mut [F128]) {
        for (row, &weight) in rows.iter().zip(weights) {
            if weight == F128::ZERO {
                continue;
            }
            let weight = if scale == F128::ONE {
                weight
            } else {
                scale * weight
            };
            for &column in &row.terms {
                out[column as usize] += weight;
            }
            if row.constant {
                out[self.constant] += weight;
            }
        }
    }
}

impl LincheckCircuit for QuadraticCircuit<'_> {
    fn n_cols(&self) -> usize {
        self.k
    }
    fn fold_alpha_batched(&self, alpha: F128, weights: &[F128]) -> Vec<F128> {
        let mut out = vec![F128::ZERO; self.k];
        self.scatter(&self.layer.left, weights, alpha, &mut out);
        self.scatter(&self.layer.right, weights, F128::ONE, &mut out);
        out
    }
    fn fold_split(&self, weights: &[F128]) -> (Vec<F128>, Vec<F128>) {
        let mut a = vec![F128::ZERO; self.k];
        let mut b = vec![F128::ZERO; self.k];
        self.scatter(&self.layer.left, weights, F128::ONE, &mut a);
        self.scatter(&self.layer.right, weights, F128::ONE, &mut b);
        (a, b)
    }
    fn const_pin_col(&self) -> Option<usize> {
        Some(self.constant)
    }
}

fn challenger(seed: E) -> FsChallenger {
    let mut challenger = FsChallenger::new(b"zoltraak/flock/checks/v4/grouped");
    challenger.observe_f128(F128::new(seed.c0, seed.c1));
    challenger
}

fn codec(limit: u64) -> impl Options {
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(limit)
        .reject_trailing_bytes()
}

#[cfg(feature = "prover")]
fn write_proof(
    transcript: &mut crate::prover::ProverState,
    proof: &BooleanPiopProof,
) -> Result<()> {
    let bytes = codec(u64::MAX)
        .serialize(proof)
        .map_err(|_| Error::Reduction("Flock proof encoding"))?;
    transcript.add_scalar(primitives::field::F128::new(bytes.len() as u64, 0));
    for chunk in bytes.chunks(8) {
        let mut word = [0; 8];
        word[..chunk.len()].copy_from_slice(chunk);
        transcript.add_scalar(primitives::field::F128::new(u64::from_le_bytes(word), 0));
    }
    Ok(())
}

fn read_proof(
    transcript: &mut crate::transcript::ProofTranscript,
    limit: u64,
) -> Result<BooleanPiopProof> {
    let length = transcript.next_scalar()?;
    crate::error::require(length.c1 == 0 && length.c0 <= limit, "Flock proof length")?;
    let length = length.c0 as usize;
    let mut bytes = Vec::with_capacity(length);
    for offset in (0..length).step_by(8) {
        let value = transcript.next_scalar()?;
        crate::error::require(value.c1 == 0, "Flock proof word")?;
        let word = value.c0.to_le_bytes();
        let used = (length - offset).min(8);
        crate::error::require(word[used..].iter().all(|&b| b == 0), "Flock proof padding")?;
        bytes.extend_from_slice(&word[..used]);
    }
    codec(limit)
        .deserialize(&bytes)
        .map_err(|_| Error::Reduction("Flock proof encoding"))
}

fn layout(
    program: &Program,
    statement: &Statement,
    prepared: &PreparedChecks,
) -> Result<flock_core::checks_grouped::GroupedLayout> {
    let shapes = program
        .components
        .iter()
        .enumerate()
        .map(|(i, c)| {
            Ok(checks::Shape {
                bits: c.witness_words as usize * 64,
                constant: prepared.component(i)?.constant,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    flock_core::checks_grouped::GroupedLayout::new(
        &shapes,
        &statement
            .counts
            .iter()
            .map(|&n| n as usize)
            .collect::<Vec<_>>(),
        &program
            .components
            .iter()
            .enumerate()
            .map(|(c, s)| {
                if s.relation == crate::description::LocalRelation::KeccakF1600 {
                    0
                } else {
                    c + 1
                }
            })
            .collect::<Vec<_>>(),
    )
    .map_err(Error::Reduction)
}

#[cfg(feature = "prover")]
pub(crate) fn prove(
    transcript: &mut crate::prover::ProverState,
    program: &Program,
    statement: &Statement,
    execution: &crate::prover::Execution,
) -> Result<(Vec<reduction::WordClaim>, witness::PackedWitness)> {
    let _span = tracing::info_span!("Flock checks").entered();
    let prepared = execution.compiled().flock_checks();
    let layout = layout(program, statement, prepared)?;
    let circuits = program
        .components
        .iter()
        .enumerate()
        .map(|(i, c)| Ok(prepared.component(i)?.circuit(c)))
        .collect::<Result<Vec<_>>>()?;
    let storage = input::collect(program, execution, prepared)?;
    let rows = storage
        .iter()
        .map(|slot| {
            slot.iter()
                .map(|r| checks::Row {
                    z: r.z,
                    a: &r.ab[0],
                    b: &r.ab[1],
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let inputs = rows
        .iter()
        .zip(&circuits)
        .map(|(rows, circuit)| checks::Input { rows, circuit })
        .collect::<Vec<_>>();
    let mut challenger = challenger(crate::prover::scalar(transcript.sample()));
    let (proof, claims, stripes, slices) = prepared
        .pool(parallel::num_threads())
        .install(|| {
            layout.prove_capture(
                &inputs,
                primitives::bits::bit_transpose_64bytes,
                &mut challenger,
            )
        })
        .map_err(Error::Reduction)?;
    write_proof(transcript, &proof)?;
    for slice in &slices {
        for &v in slice {
            transcript.add_scalar(primitives::field::F128::new(v.lo, v.hi));
        }
    }

    let mut packed = (0..program.components.len())
        .map(|_| None)
        .collect::<Vec<_>>();
    let stripes = stripes
        .into_iter()
        .map(std::sync::Arc::new)
        .collect::<Vec<_>>();
    for part in layout.parts() {
        packed[part.component] = Some(witness::PackedComponent {
            bytes: stripes[part.group].clone(),
            first: part.first,
            column: 0,
            union_bits: 1 << part.k_log,
        });
    }
    Ok((
        claims
            .iter()
            .zip(slices)
            .map(|(claim, slices)| {
                witness::word_claim(program, &layout, claim, slices.map(|v| E::new(v.lo, v.hi)))
            })
            .collect(),
        witness::PackedWitness(packed),
    ))
}

pub(crate) fn verify(
    transcript: &mut crate::transcript::ProofTranscript,
    program: &Program,
    statement: &Statement,
    prepared: &PreparedChecks,
) -> Result<Vec<reduction::WordClaim>> {
    let layout = layout(program, statement, prepared)?;
    let circuits = program
        .components
        .iter()
        .enumerate()
        .map(|(i, c)| Ok(prepared.component(i)?.circuit(c)))
        .collect::<Result<Vec<_>>>()?;
    let circuits = circuits
        .iter()
        .map(|c| c as &dyn LincheckCircuit)
        .collect::<Vec<_>>();
    let mut challenger = challenger(transcript.sample());
    let proof = read_proof(transcript, layout.proof_limit())?;
    let claims = prepared
        .pool(1)
        .install(|| layout.verify(&circuits, &proof, &mut challenger))
        .map_err(Error::Reduction)?;
    claims
        .iter()
        .map(|claim| {
            let slices: [E; 64] = transcript.next_scalars(64)?.try_into().unwrap();
            let bit = claim
                .point
                .z_skip
                .weights(6)
                .into_iter()
                .map(|v| E::new(v.lo, v.hi))
                .collect::<Vec<_>>();
            crate::error::require(
                crate::transcript::dot(&bit, &slices) == E::new(claim.value.lo, claim.value.hi),
                "Flock slice claim",
            )?;
            Ok(witness::word_claim(program, &layout, claim, slices))
        })
        .collect()
}
