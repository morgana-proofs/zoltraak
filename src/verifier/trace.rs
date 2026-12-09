//! Witness records for the recursive verifier, collected when replaying a checked child.
use super::{protocol::Transcript, round_matrix::WirePoint};

/// The recursive witness can refer to the offsets in the previously checked
/// scalar stream. Only this observer needs access to a byte reader's position.
pub(super) struct Recording<'a, T: Transcript> {
    pub scalars: &'a [T::F],
    pub output: &'a mut ChildTrace<T::F>,
    cursor: fn(&T) -> usize,
}
impl<T: Transcript> Recording<'_, T> {
    pub fn position(&self, transcript: &T) -> usize {
        (self.cursor)(transcript)
    }
}

use crate::E;

/// Witness for the recursive round circuit. Each coordinate stores the
/// compressed polynomial actually observed by the child, then its challenge.
#[derive(Default)]
pub(crate) struct ChildTrace<F = E> {
    pub prefix_end: usize,
    #[cfg(feature = "prover")]
    pub read: leanvm_verifier::Read,
    #[cfg(feature = "prover")]
    pub whir: Vec<super::whir_trace::Level>,
    pub tiling: Vec<TileEvaluation<F>>,
    pub rounds: Vec<ChiTrace<F>>,
    pub endpoint: Option<EndpointTrace<F>>,
}
#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(crate) struct TileEvaluation<F = E> {
    pub kind: usize,
    pub axes: [Vec<F>; 4],
    pub value: F,
}
#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(crate) struct ChiTrace<F = E> {
    pub count: usize,
    pub value: F,
    pub mu: [F; 16],
    pub pack: Vec<F>,
    pub old_wire: WirePoint<F>,
    pub old_beta: Option<F>,
    pub coeff: Vec<F>,
    pub xi: F,
    pub nonce: F,
    pub pack_messages: Vec<[F; 3]>,
    pub wire_messages: Vec<[F; 4]>,
    pub operands: [F; 3],
    pub projection: F,
    pub beta: F,
}
#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(crate) struct EndpointTrace<F = E> {
    pub value: F,
    pub mu: [F; 16],
    pub pack: Vec<F>,
    pub wire: WirePoint<F>,
    pub beta: F,
    pub messages: Vec<[F; 3]>,
    pub opening: F,
}

#[cfg(feature = "prover")]
impl super::Verifier {
    /// Materialize recursion witnesses from a checked child reduction. The
    /// second walk uses the exact bytes and scalar stream of that first pass.
    pub(crate) fn trace_child(
        &self,
        statement: &crate::Statement,
        header: &super::Header,
        proof: &crate::Proof,
        output: &mut ChildTrace,
    ) -> crate::Result<super::ChildObligations> {
        use super::{execution, native::ExecutionProof, round_matrix::Projections, whir_trace};
        use crate::transcript::ProofTranscript;
        let input = crate::error::rejection_result(ExecutionProof::new(self, statement, header, proof), "child execution proof")?;
        let (checked, read) = crate::error::rejection_result(input.checked(None), "child execution proof")?;
        let advice: Vec<_> = checked.keccak.iter().map(|q| q.value).collect();
        let mut replay = ProofTranscript::new(input.bytes, self.id, input.public_digest, false);
        let mut projections = Projections {
            advice: Some(&advice),
            trace: Some(Recording {
                scalars: &read.scalars,
                output,
                cursor: ProofTranscript::scalars_read,
            }),
            claims: Vec::new(),
        };
        let (_, opening) =
            crate::error::rejection_result(execution::reduce_to_opening(&mut replay, &input.shape, input.lanes, &mut projections), "child execution proof")?;
        let _ = leanvm_verifier::ring_switch::ring_switch(
            opening.witness.point,
            &opening.witness.values,
            &mut replay,
        )?;
        output.whir = whir_trace::read(
            &mut replay,
            opening.root,
            opening.stack,
            opening.lanes,
            opening.rate,
        )?;
        replay.finish()?;
        output.read = read;
        Ok(checked)
    }
}
