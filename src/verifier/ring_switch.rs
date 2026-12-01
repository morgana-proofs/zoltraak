//! Complete the ring switch before the packed jagged reduction.

use super::sumcheck;
use crate::Result;
use crate::claims::{EvaluationClaim, SliceClaim};
use crate::description::Layout;
use crate::error::require;
use crate::transcript::ProofTranscript;

pub fn verify(
    transcript: &mut ProofTranscript,
    layout: &Layout,
    claim: &SliceClaim,
) -> Result<EvaluationClaim> {
    let _span = super::profile::span!("Verify ring switch");
    let (target, weight) =
        leanvm_verifier::ring_switch::ring_switch(claim.point.clone(), &claim.values, transcript)?;
    let terminal = sumcheck::verify(transcript, target, layout.word_vars(), 2)?;
    let value = transcript.next_scalar()?;
    require(
        terminal.value == value * weight(&terminal.point),
        "ring switch",
    )?;
    Ok(EvaluationClaim {
        point: terminal.point,
        value,
    })
}
