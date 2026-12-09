//! Morglir tiled RCS, revision 0.2. One commitment to compact words and one
//! deferred functional of the fixed eight-channel program tensor.
//!
//! Build a [`Verifier`] once per program. [`Verifier::verify`] makes the
//! final decision. [`Verifier::verify_core`] exposes the obligation for
//! callers that accumulate it with [`Verifier::fold`]. [`Verifier::extract`]
//! specializes the same execution decision to public inputs for evaluation in Lean.
//!
//! A callable Keccak-f receives 25 input and 25 expected output lanes.
//! Each call additionally commits its private 25-lane state after twelve rounds.
//! Both halves reduce through one twelve-level packed chi GKR. Their base
//! round shares challenges with ordinary Boolean and native R1CS and the
//! tuple-product frontier. The initial tiling authenticates the endpoints
//! with the other witness claim in one bit-view ringswitch and WHIR opening.
pub(crate) mod accumulation;
pub use accumulation::{FoldChild, MatrixPair};
pub mod component;
mod execution;
mod extract;
pub use extract::ExtractedVerifier;
mod keccak;
mod native;
mod opening;
mod program;
pub(crate) mod protocol;
#[cfg(feature = "prover")]
pub(crate) mod prover;
#[cfg(feature = "prover")]
pub use prover::pack_frames;
pub(crate) mod product;
mod quadratic;
mod rmfe;
pub(crate) mod round_matrix;
pub use round_matrix::RoundMatrixClaim;
pub(crate) mod shape;
mod sumcheck;
mod tensor;
mod tiling;
pub(crate) mod trace;
pub(crate) use tiling::basis_power;
#[cfg(feature = "prover")]
pub(crate) use tiling::word_basis as tiling_basis;
#[cfg(feature = "prover")]
pub(crate) mod whir_trace;

use std::ops::ControlFlow::{Break, Continue};

/// Control flow for proof verification. Break rejects the proof.
pub type Verification<T> = std::ops::ControlFlow<(), T>;

/// The native verifier decision.
pub type Predicate = bool;

use crate::{Digest, E, Proof, Statement, transcript::grinding_bits};
use native::ExecutionProof;
use protocol::Transcript;
pub use shape::{
    BooleanBackend, Channel, Component, Entry, Header, Interval, Profile, Program, Tile, View,
};
pub use tensor::{Accumulator, TemplateClaim};
#[derive(Clone, Debug)]
pub struct ChildObligations {
    pub tensor: TemplateClaim,
    pub keccak: Vec<RoundMatrixClaim>,
}
pub struct Verifier {
    program: Program,
    id: Digest,
    fixed: Vec<Entry>,
    #[cfg(feature = "prover")]
    maps: std::sync::OnceLock<prover::PreparedMaps>,
    #[cfg(feature = "prover")]
    fold_matrices: std::sync::OnceLock<prover::FoldMatrices>,
}
fn query<T: Transcript>(t: &mut T, n: usize) -> Verification<Vec<T::F>> {
    t.grind_check(grinding_bits(n as u128))?;
    Continue(t.samples(n))
}
impl Verifier {
    pub fn new(program: Program) -> Self {
        if let Break(detail) = program.validate() {
            crate::error::must_not_happen(crate::ErrorPath::Description, detail);
        }
        let id = program.identity();
        let fixed = program
            .components
            .iter()
            .position(|c| c.keccak)
            .map(keccak::fixed_entries)
            .unwrap_or_default();
        Self {
            program,
            id,
            fixed,
            #[cfg(feature = "prover")]
            maps: Default::default(),
            #[cfg(feature = "prover")]
            fold_matrices: Default::default(),
        }
    }
    fn entries(&self) -> impl Iterator<Item = &Entry> {
        self.program.tensor.iter().chain(&self.fixed)
    }
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn program_id(&self) -> Digest {
        self.id
    }
    /// Check the execution proof and directly evaluate its remaining fixed tensor claim.
    #[must_use]
    pub fn verify(&self, statement: &Statement, header: &Header, proof: &Proof) -> Predicate {
        let Continue(claim) = self.verify_core(statement, header, proof) else {
            return false;
        };
        self.decide_fresh(&claim)
    }
    /// Authenticate the witness and return the tensor equality that still needs a decision.
    pub fn verify_core(
        &self,
        statement: &Statement,
        header: &Header,
        proof: &Proof,
    ) -> Verification<TemplateClaim> {
        Continue(self.child_obligations(statement, header, proof)?.tensor)
    }
    /// Recovers the twelve round-matrix evaluations for an honest child's advice.
    pub fn child_obligations(
        &self,
        statement: &Statement,
        header: &Header,
        proof: &Proof,
    ) -> Verification<ChildObligations> {
        Continue(ExecutionProof::new(self, statement, header, proof)?
            .checked(None)?
            .0)
    }
    /// Verifies the proof conditional on T and the returned K obligations.
    pub fn defer_child(
        &self,
        statement: &Statement,
        header: &Header,
        proof: &Proof,
        advice: &[E],
    ) -> Verification<ChildObligations> {
        Continue(ExecutionProof::new(self, statement, header, proof)?
            .checked(Some(advice))?
            .0)
    }
}
