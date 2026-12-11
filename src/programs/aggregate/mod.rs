//! One program key for direct XMSS verification and recursive aggregation.
//! The statement contains the ordered public-key/message rows and point
//! openings of the program tensor and the 1,600-wire Keccak linear map.
//! A node verifies a signature on a singleton, or verifies a child proof
//! over a proper contiguous subrange with at least two rows. One quadratic
//! sumcheck folds every child’s carried openings and fresh obligations.
//! The final receiver supplies the public rows to [`AggregateProgram::verify`].
use crate::description::WordSource;
use crate::programs::xmss_1_layer::{self as xmss, Claim};
mod child;
mod closing;
mod common;
mod field;
mod fold;
mod gate;
mod header;
mod keccak;
mod merkle;
mod partition;
mod shape;
mod sponge;
mod tiling;
mod transcript;
mod whir;
use crate::verifier::{Accumulator, BooleanBackend, Header, MatrixPair, Profile};
use crate::{Component, Digest, E, Error, Program, Proof, Result, Statement, Verifier};

const WIRES: usize = 11;
/// The WHIR schedule embedded in the recursive child verifier.
pub const CHILD_LOG_INV_RATE: usize = 2;
/// Root component of the recursive partition walk.
pub const ENTRY: u32 = partition::ROOT as u32;

/// The child proof is always interpreted under the same prepared application key.
/// The public signature pairs remain in the statement's read-once memory.
#[derive(Clone)]
pub struct NodeProof {
    pub statement: Statement,
    pub header: Header,
    pub proof: Proof,
}

pub struct AggregateProgram {
    pub verifier: Verifier,
    #[cfg(feature = "prover")]
    backend: field::Backend,
    #[cfg(feature = "prover")]
    signature_witness: Option<xmss::SignatureKernel>,
    #[cfg(feature = "prover")]
    recursive_witness: Option<field::RecursiveKernel>,
    partition: partition::Partition,
    recursive_kernels: Vec<field::Linked>,
    #[cfg(feature = "prover")]
    fold: fold::Fold,
    #[cfg(feature = "prover")]
    intake: child::Intake,
    #[cfg(feature = "prover")]
    layers: keccak::Layers,
    #[cfg(feature = "prover")]
    sponge: sponge::Prefix,
    #[cfg(feature = "prover")]
    heading: header::Heading,
    #[cfg(feature = "prover")]
    bounds: shape::Bounds,
    #[cfg(feature = "prover")]
    tiles: tiling::Tiles,
    #[cfg(feature = "prover")]
    merkle: merkle::Rows,
    #[cfg(feature = "prover")]
    ledger: transcript::Schedule,
    #[cfg(feature = "prover")]
    common: common::Phases,
    #[cfg(feature = "prover")]
    gate: gate::Gate,
    #[cfg(feature = "prover")]
    closing: closing::Closing,
    #[cfg(feature = "prover")]
    whir: whir::Opening,
}

#[cfg(feature = "prover")]
fn permutation_frame(out: &mut [Vec<Vec<u64>>], id: usize, args: &[u64]) -> Result<Vec<u64>> {
    if id != partition::PERM {
        return Err(Error::Statement("unexpected recursive permutation call"));
    }
    let input: [u64; 25] = args
        .try_into()
        .map_err(|_| Error::Statement("permutation input"))?;
    let mut value = input;
    keccak256::keccak_f(&mut value);
    out[id].push([value, input].concat());
    Ok(value.to_vec())
}

fn public_input(id: Digest, n: u32, pair: &MatrixPair) -> Vec<u64> {
    [u64::from(n)]
        .into_iter()
        .chain(id.words())
        .chain(
            pair.tensor
                .point
                .iter()
                .chain([&pair.tensor.value])
                .chain(&pair.keccak_point)
                .chain([&pair.keccak_value])
                .flat_map(|x| [x.c0, x.c1]),
        )
        .collect()
}

fn read_output(key: &Verifier, st: &Statement) -> Result<MatrixPair> {
    let bad = || Error::Statement("aggregate public statement");
    let dimension = key.program().tensor_dimension();
    let words = &st.public_input;
    if words.len() != 5 + 2 * (dimension + 2 * WIRES + 2)
        || words[0] != st.read_once.len() as u64
        || words[0] > u64::from(u32::MAX)
        || words[1..5] != key.program_id().words()
        || !matches!(st.log_inv_rate, 1 | 2)
        || !st.initial_ram.is_empty()
        || !st.final_ram.is_empty()
        || st.read_once.iter().any(|row| row.len() != 8)
    {
        return Err(bad());
    }
    let fields = words[5..]
        .chunks_exact(2)
        .map(|p| E::new(p[0], p[1]))
        .collect::<Vec<_>>();
    Ok(MatrixPair {
        tensor: Accumulator {
            program_id: key.program_id(),
            point: fields[..dimension].to_vec(),
            value: fields[dimension],
        },
        keccak_point: fields[dimension + 1..fields.len() - 1]
            .try_into()
            .map_err(|_| bad())?,
        keccak_value: fields[fields.len() - 1],
    })
}

/// The RCS description, with the same component IDs and dimensions as the
/// prepared verifier. The fixed point determines tuple and matrix widths.
pub fn program() -> Result<Program> {
    Ok(AggregateProgram::build(field::Backend::Reference)?.1)
}
/// The word DSL description for the same recursive application. Its program key
/// binds the compact component layouts.
pub fn dsl_program() -> Result<Program> {
    Ok(AggregateProgram::build(field::Backend::Dsl)?.1)
}

impl AggregateProgram {
    pub fn new() -> Result<Self> {
        Ok(Self::build(field::Backend::Reference)?.0)
    }
    pub fn with_leaf_target(
        target: crate::dsl::typed::Target<'static, bool>,
        entry: u32,
    ) -> Result<Self> {
        let leaves = xmss::program_with_target(target)?;
        Ok(Self::build_with_leaves(field::Backend::Reference, leaves, entry)?.0)
    }
    /// Prepare the self-aggregating program with word DSL components.
    pub fn new_dsl() -> Result<Self> {
        Ok(Self::build(field::Backend::Dsl)?.0)
    }
    pub fn dsl_with_leaf_target(
        target: crate::dsl::typed::Target<'static, bool>,
        entry: u32,
    ) -> Result<Self> {
        let leaves = xmss::program_with_target(target)?;
        Ok(Self::build_with_leaves(field::Backend::Dsl, leaves, entry)?.0)
    }

    /// Emits the recursively linked witness kernels for this application key.
    pub fn recursive_witness_source(&self) -> Result<String> {
        use std::fmt::Write;

        let partition::Partition::Dsl(partition) = &self.partition else {
            return Err(Error::Description("expected the recursive word DSL".into()));
        };
        let kernels: Vec<_> = partition
            .iter()
            .chain(self.recursive_kernels.iter().map(field::linked_kernel))
            .collect();
        let mut source = crate::dsl::rust_recursive_witness(&kernels)?;
        writeln!(source, "\npub const PROGRAM_ID: [u8; 32] = {:?};", self.verifier.program_id().0)
            .expect("writing to a string cannot fail");
        Ok(source)
    }
    fn build(backend: field::Backend) -> Result<(Self, Program)> {
        Self::build_with_leaves(backend, xmss::program()?, ENTRY)
    }

    fn build_with_leaves(
        backend: field::Backend,
        leaves: Program,
        entry: u32,
    ) -> Result<(Self, Program)> {
        if entry != ENTRY {
            return Err(Error::Statement("expected the recursive partition entry"));
        }
        let profile = Profile {
            boolean: BooleanBackend::Rmfe16,
            ..Default::default()
        };
        let initial = crate::verifier::Program::from_rcs(&leaves, profile)?;
        let mut shape = fold::Layout::from(&initial);
        let mut metadata = initial.components;
        loop {
            let mut source = leaves.clone();
            source.entry = entry;
            let neutral = MatrixPair::neutral(Digest([0; 32]), shape.tensor(), shape.rows());
            let partition = partition::build(
                &mut source,
                &public_input(neutral.tensor.program_id, 0, &neutral),
                backend,
            )?;
            let mut source = field::Assembly::new(source, backend);
            let fold = fold::Fold::build(&mut source, shape);
            let intake = child::Intake::build(&mut source, shape);
            let layers = keccak::Layers::build(&mut source, profile.y_max as usize);
            let sponge = sponge::Prefix::build(&mut source, profile.y_max as usize);
            let heading = header::Heading::build(&mut source, shape)?;
            let bounds = shape::Bounds::build(&mut source, shape, &metadata);
            let tiles = tiling::Tiles::build(&mut source, shape);
            let merkle = merkle::Rows::build(&mut source);
            let ledger = transcript::Schedule::build(&mut source);
            let common = common::Phases::build(&mut source, shape);
            let gate = gate::Gate::build(&mut source, shape);
            let closing = closing::Closing::build(&mut source, shape);
            let whir = whir::Opening::build(&mut source);
            let (source, recursive_kernels) = source.finish()?;
            let program = crate::verifier::Program::from_rcs(&source, profile)?;
            let next = fold::Layout::from(&program);
            if shape == next && metadata == program.components {
                #[cfg(not(feature = "prover"))]
                let _ = (
                    fold, intake, layers, sponge, heading, bounds, tiles, merkle,
                    ledger, common, gate, closing, whir,
                );
                return Ok((
                    Self {
                        #[cfg(feature = "prover")]
                        backend,
                        #[cfg(feature = "prover")]
                        signature_witness: None,
                        #[cfg(feature = "prover")]
                        recursive_witness: None,
                        verifier: Verifier::new(program)?,
                        partition,
                        recursive_kernels,
                        #[cfg(feature = "prover")]
                        fold,
                        #[cfg(feature = "prover")]
                        intake,
                        #[cfg(feature = "prover")]
                        layers,
                        #[cfg(feature = "prover")]
                        sponge,
                        #[cfg(feature = "prover")]
                        heading,
                        #[cfg(feature = "prover")]
                        bounds,
                        #[cfg(feature = "prover")]
                        tiles,
                        #[cfg(feature = "prover")]
                        merkle,
                        #[cfg(feature = "prover")]
                        ledger,
                        #[cfg(feature = "prover")]
                        common,
                        #[cfg(feature = "prover")]
                        gate,
                        #[cfg(feature = "prover")]
                        closing,
                        #[cfg(feature = "prover")]
                        whir,
                    },
                    source,
                ));
            }
            shape = next;
            metadata = program.components;
        }
    }

    /// Final receiver decision, including the two carried matrix openings.
    pub fn verify(&self, pairs: &[Claim], node: &NodeProof) -> Result<MatrixPair> {
        let carried = read_output(&self.verifier, &node.statement)?;
        if !pairs
            .iter()
            .map(Claim::words)
            .eq(node.statement.read_once.iter().cloned())
        {
            return Err(Error::Statement("aggregate signature rows"));
        }
        self.verifier
            .verify(&node.statement, &node.header, &node.proof)?;
        self.verifier.decide_pair(&carried)?;
        Ok(carried)
    }
}

#[cfg(feature = "prover")]
mod prove;
#[cfg(feature = "prover")]
pub use field::{RecursiveHost, RecursiveKernel};
#[cfg(feature = "prover")]
pub use prove::{PreparedChildren, Segment};

#[cfg(all(test, feature = "prover"))]
mod tests;
