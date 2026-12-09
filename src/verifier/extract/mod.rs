//! Specialize the production verifier to validated public inputs. Reads and
//! challenges allocate symbolic values. Equality checks become instructions.
//! The extractor takes no proof and never instantiates a Fiat–Shamir challenge.
mod scalar;

use super::{
    Verifier, execution,
    protocol::{CommitmentTranscript, StackOpening, Transcript},
    round_matrix::Projections,
    shape::{Header, Shape},
};
use super::Verification;
use std::ops::ControlFlow::Continue;
use crate::Statement;
use scalar::{Recorder, Value};
use serde::Serialize;

/// Format consumed by `RCSModel.Verifier.Program`. The caller must derive this
/// object from the intended program, statement and layout before checking proofs.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ExtractedVerifier {
    version: u32,
    program_id: [u64; 4],
    public_digest: [u64; 4],
    instructions: Vec<Instruction>,
}

// Results occupy consecutive registers in emission order. Checks and commitment
// effects have no field result. Operand lists refer only to earlier registers.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
enum Instruction {
    Literal(u64, u64),
    Add(usize, usize),
    Mul(usize, usize),
    EqKernel(Vec<usize>),
    Dot(Vec<usize>, Vec<usize>),
    Mle(Vec<usize>, Vec<usize>),
    KeccakTranspose(Vec<usize>),
    Read,
    Sample,
    Grind(u32),
    Check(usize, usize, &'static str),
    RoundPoly(usize, usize, Option<usize>),
    CommitStack(usize, usize),
    ReadOod(usize),
    OpenStack(usize, usize, Vec<usize>, Vec<usize>),
}

impl Verifier {
    /// Extract the complete execution decision, including the fixed tensor
    /// equality. The lane-count suffix remains a run-time input of the Lean verifier.
    pub fn extract(&self, statement: &Statement, header: &Header) -> ExtractedVerifier {
        let shape = match Shape::new(self, statement, header) {
            Continue(shape) => shape,
            std::ops::ControlFlow::Break(detail) => {
                crate::error::must_not_happen(crate::ErrorPath::ComponentExtraction, detail);
            }
        };
        let recorder = Recorder::default();
        let mut t = SymbolicTranscript {
            recorder: &recorder,
        };
        let Continue(claim) = execution::reduce(&mut t, &shape, (), &mut Projections::default()) else {
            crate::error::must_not_happen(crate::ErrorPath::ComponentExtraction, "symbolic reduction rejected");
        };
        if self.check_fresh(&claim, |a, b, label| t.check_equal(a, b, label)).is_break() {
            crate::error::must_not_happen(crate::ErrorPath::ComponentExtraction, "symbolic tensor decision rejected");
        }
        ExtractedVerifier {
            version: 1,
            program_id: self.id.words(),
            public_digest: header.digest(statement).words(),
            instructions: recorder.finish(),
        }
    }
}

struct SymbolicTranscript<'a> {
    recorder: &'a Recorder,
}

impl<'a> Transcript for SymbolicTranscript<'a> {
    type F = Value<'a>;
    fn next_scalar(&mut self) -> Verification<Self::F> {
        Continue(self.recorder.scalar(Instruction::Read))
    }
    fn sample(&mut self) -> Self::F {
        self.recorder.scalar(Instruction::Sample)
    }
    fn grind_check(&mut self, bits: u32) -> Verification<()> {
        self.recorder.effect(Instruction::Grind(bits));
        Continue(())
    }
    fn check_equal(&mut self, a: Self::F, b: Self::F, label: &'static str) -> Verification<()> {
        let r = self.recorder;
        r.effect(Instruction::Check(r.id(a), r.id(b), label));
        Continue(())
    }
    fn sumcheck_round_poly(
        &mut self,
        count: usize,
        claim: Self::F,
        eq: Option<Self::F>,
    ) -> Verification<Vec<Self::F>> {
        let r = self.recorder;
        Continue(r.vector(
            Instruction::RoundPoly(count, r.id(claim), eq.map(|x| r.id(x))),
            count,
        ))
    }
}

impl CommitmentTranscript for SymbolicTranscript<'_> {
    // The transcript's commitment table holds the root. readOod stores the
    // actual OOD claim in the Lean interpreter until openStack consumes it.
    type Lanes = ();
    type Root = ();
    type Ood = ();
    fn commit_stack(&mut self, stack: usize, rate: usize, (): ()) -> Verification<()> {
        self.recorder.effect(Instruction::CommitStack(stack, rate));
        Continue(())
    }
    fn read_ood(&mut self, stack: usize) -> Verification<()> {
        self.recorder.effect(Instruction::ReadOod(stack));
        Continue(())
    }
    fn open_stack(&mut self, opening: StackOpening<Self>) -> Verification<()> {
        let r = self.recorder;
        r.effect(Instruction::OpenStack(
            opening.stack,
            opening.rate,
            r.ids(&opening.witness.point),
            r.ids(&opening.witness.values),
        ));
        Continue(())
    }
}
