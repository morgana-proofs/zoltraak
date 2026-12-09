//! Byte-level execution proofs and the native interpretation of transcript effects.
use super::{
    ChildObligations, Header, Verifier, execution,
    protocol::{CommitmentTranscript, StackOpening, Transcript},
    round_matrix::Projections,
    shape::Shape,
};
use crate::{Digest, E, Result, Statement, error::require, transcript::ProofTranscript};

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
    ) -> Result<Self> {
        let shape = Shape::new(key, statement, header)?;
        let (&lanes, bytes) = proof
            .split_last()
            .ok_or(crate::Error::Statement("empty execution proof"))?;
        let lanes = usize::from(lanes);
        require(
            (1..=1 << leanvm_verifier::INITIAL_FOLDING_FACTOR).contains(&lanes),
            "WHIR level-zero lane count",
        )?;
        Ok(Self {
            shape,
            bytes,
            lanes,
            public_digest: header.digest(statement),
        })
    }

    pub fn checked(
        &self,
        advice: Option<&[E]>,
    ) -> Result<(ChildObligations, leanvm_verifier::Read)> {
        let mut t = ProofTranscript::new(self.bytes, self.shape.key.id, self.public_digest, true);
        let mut projections = Projections {
            advice,
            ..Default::default()
        };
        let tensor = execution::reduce(&mut t, &self.shape, self.lanes, &mut projections)?;
        let read = t.finish()?;
        require(
            advice.is_none_or(|v| v.len() == projections.claims.len()),
            "Keccak matrix advice length",
        )?;
        Ok((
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
    fn next_scalar(&mut self) -> Result<E> {
        Ok(ProofTranscript::next_scalar(self)?)
    }
    fn next_scalars(&mut self, n: usize) -> Result<Vec<E>> {
        Ok(ProofTranscript::next_scalars(self, n)?)
    }
    fn sample(&mut self) -> E {
        ProofTranscript::sample(self)
    }
    fn samples(&mut self, n: usize) -> Vec<E> {
        ProofTranscript::samples(self, n)
    }
    fn grind_check(&mut self, bits: u32) -> Result<()> {
        Ok(ProofTranscript::grind_check(self, bits)?)
    }
    fn check_equal(&mut self, left: E, right: E, label: &'static str) -> Result<()> {
        require(left == right, label)
    }
    fn sumcheck_round_poly(
        &mut self,
        count: usize,
        claim: E,
        equality: Option<E>,
    ) -> Result<Vec<E>> {
        Ok(ProofTranscript::sumcheck_round_poly(
            self, count, claim, equality,
        )?)
    }
}

impl CommitmentTranscript for ProofTranscript<'_> {
    type Lanes = usize;
    type Root = Digest;
    type Ood = leanvm_verifier::StackClaim<'static>;
    fn commit_stack(&mut self, _stack: usize, _rate: usize, _lanes: usize) -> Result<Digest> {
        Ok(Digest::from_halves(
            self.next_scalar()?,
            self.next_scalar()?,
        ))
    }
    fn read_ood(&mut self, stack: usize) -> Result<Self::Ood> {
        Ok(leanvm_verifier::read_ood(
            self,
            stack,
            leanvm_verifier::OOD_GRINDING_BITS,
        )?)
    }
    fn open_stack(&mut self, opening: StackOpening<Self>) -> Result<()> {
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
            leanvm_verifier::ring_switch::ring_switch(witness.point, &witness.values, self)?;
        let claims: [leanvm_verifier::StackClaim; 2] = [
            (
                Box::new(move |x| {
                    weight(&x[..width]) * crate::transcript::eq_index(&x[width..], 0)
                }),
                target,
            ),
            ood,
        ];
        leanvm_verifier::verify_stacked_opening(self, root, stack, lanes, rate, &claims)?;
        Ok(())
    }
}
