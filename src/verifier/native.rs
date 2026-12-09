//! Byte-level execution proofs and the native interpretation of transcript effects.
use super::{
    ChildObligations, Header, Verification, Verifier, execution,
    protocol::{CommitmentTranscript, StackOpening, Transcript},
    round_matrix::Projections,
    shape::Shape,
};
use crate::{
    Digest, E, Statement,
    error::{require_predicate, transcript_control},
    transcript::ProofTranscript,
};
use std::ops::ControlFlow::{Break, Continue};

pub(super) struct ExecutionProof<'a> {
    pub shape: Shape<'a>,
    pub lanes: usize,
    pub bytes: &'a [u8],
    pub public_digest: Digest,
}

impl<'a> ExecutionProof<'a> {
    pub fn new(
        key: &'a Verifier,
        statement: &'a Statement,
        header: &'a Header,
        proof: &'a [u8],
    ) -> Verification<Self> {
        let Continue(shape) = Shape::new(key, statement, header) else {
            return Break(());
        };
        let Some((&lanes, bytes)) = proof.split_last() else {
            return Break(());
        };
        let lanes = usize::from(lanes);
        require_predicate((1..=1 << leanvm_verifier::INITIAL_FOLDING_FACTOR).contains(&lanes))?;
        Continue(Self {
            shape,
            bytes,
            lanes,
            public_digest: header.digest(statement),
        })
    }

    pub fn checked(
        &self,
        advice: Option<&[E]>,
    ) -> Verification<(ChildObligations, leanvm_verifier::Read)> {
        let mut t = ProofTranscript::new(self.bytes, self.shape.key.id, self.public_digest, true);
        let mut projections = Projections {
            advice,
            ..Default::default()
        };
        let tensor = execution::reduce(&mut t, &self.shape, self.lanes, &mut projections)?;
        let read = transcript_control(t.finish())?;
        require_predicate(advice.is_none_or(|v| v.len() == projections.claims.len()))?;
        Continue((
            ChildObligations {
                tensor,
                keccak: projections.claims,
            },
            read,
        ))
    }
}

impl Transcript for ProofTranscript<'_> {
    type F = E;
    fn next_scalar(&mut self) -> Verification<E> {
        transcript_control(ProofTranscript::next_scalar(self))
    }
    fn next_scalars(&mut self, n: usize) -> Verification<Vec<E>> {
        transcript_control(ProofTranscript::next_scalars(self, n))
    }
    fn sample(&mut self) -> E {
        ProofTranscript::sample(self)
    }
    fn samples(&mut self, n: usize) -> Vec<E> {
        ProofTranscript::samples(self, n)
    }
    fn grind_check(&mut self, bits: u32) -> Verification<()> {
        transcript_control(ProofTranscript::grind_check(self, bits))
    }
    fn check_equal(&mut self, left: E, right: E, _label: &'static str) -> Verification<()> {
        require_predicate(left == right)
    }
    fn sumcheck_round_poly(
        &mut self,
        count: usize,
        claim: E,
        equality: Option<E>,
    ) -> Verification<Vec<E>> {
        transcript_control(ProofTranscript::sumcheck_round_poly(
            self, count, claim, equality,
        ))
    }
}

impl CommitmentTranscript for ProofTranscript<'_> {
    type Lanes = usize;
    type Root = Digest;
    type Ood = leanvm_verifier::StackClaim<'static>;
    fn commit_stack(&mut self, _stack: usize, _rate: usize, _lanes: usize) -> Verification<Digest> {
        Continue(Digest::from_halves(
            Transcript::next_scalar(self)?,
            Transcript::next_scalar(self)?,
        ))
    }
    fn read_ood(&mut self, stack: usize) -> Verification<Self::Ood> {
        transcript_control(leanvm_verifier::read_ood(
            self,
            stack,
            leanvm_verifier::OOD_GRINDING_BITS,
        ))
    }
    fn open_stack(&mut self, opening: StackOpening<Self>) -> Verification<()> {
        let StackOpening {
            root,
            ood,
            stack,
            rate,
            lanes,
            witness,
        } = opening;
        let width = witness.point.len();
        let (target, weight) =
            transcript_control(leanvm_verifier::ring_switch::ring_switch(witness.point, &witness.values, self))?;
        let claims: [leanvm_verifier::StackClaim; 2] = [
            (
                Box::new(move |x| {
                    weight(&x[..width]) * crate::transcript::eq_index(&x[width..], 0)
                }),
                target,
            ),
            ood,
        ];
        transcript_control(leanvm_verifier::verify_stacked_opening(self, root, stack, lanes, rate, &claims))
    }
}
