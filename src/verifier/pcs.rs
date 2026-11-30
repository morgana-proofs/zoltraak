use crate::claims::EvaluationClaim;
use crate::description::Layout;
use crate::transcript::{ProofTranscript, eq_eval};
use crate::{Digest, E, Result, Statement};

pub struct Commitment {
    root: Digest,
    ood: leanvm_verifier::StackClaim<'static>,
}

pub fn read_commitment(transcript: &mut ProofTranscript, log: usize) -> Result<Commitment> {
    let _span = super::profile::span!("Verify commitment");
    let halves = transcript.next_scalars(2)?;
    let root = Digest::from_halves(halves[0], halves[1]);
    let ood = leanvm_verifier::read_ood(transcript, log, leanvm_verifier::OOD_GRINDING_BITS)?;
    Ok(Commitment { root, ood })
}

pub fn verify(
    transcript: &mut ProofTranscript,
    statement: &Statement,
    layout: &Layout,
    commitment: Commitment,
    dense: EvaluationClaim,
) -> Result<()> {
    let _span = super::profile::span!("Verify PCS");
    // The upstream mixed opener samples its map even with no ring claims.
    transcript.grind_check(leanvm_verifier::BATCH_GRINDING_BITS)?;
    let _: Vec<E> = transcript.samples(16);
    let claims: Vec<leanvm_verifier::StackClaim> = vec![
        (Box::new(move |x| eq_eval(&dense.point, x)), dense.value),
        commitment.ood,
    ];
    leanvm_verifier::verify_stacked_opening(
        transcript,
        commitment.root,
        layout.stack_log,
        statement.log_inv_rate as usize,
        &claims,
    )?;
    Ok(())
}
