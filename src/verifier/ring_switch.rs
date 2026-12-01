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

#[cfg(feature = "flock")]
pub(crate) fn verify_batch(
    transcript: &mut ProofTranscript,
    layout: &Layout,
    native: &SliceClaim,
    flock: &[crate::flock::ring_switch::Claim],
) -> Result<EvaluationClaim> {
    use crate::transcript::{ONE, ZERO};
    let _span = super::profile::span!("Verify ring switch");
    let mut claims = crate::flock::ring_switch::verify(transcript, layout, flock)?;
    claims.push(crate::claims::RingClaim {
        values: native.values,
        terms: vec![(ONE, native.point.clone())],
    });
    transcript.grind_check(leanvm_verifier::BATCH_GRINDING_BITS.max(
        crate::transcript::grinding_bits(claims.len().saturating_sub(1) as u128),
    ))?;
    let challenges = transcript.samples(16);
    let (f, g) = challenges.split_at(8);
    let coefficients = leanvm_verifier::ring_switch::ring_coefficients(f, g);
    let lambda = transcript.sample();
    let mut scale = ONE;
    let mut target = ZERO;
    for claim in &claims {
        target += scale * leanvm_verifier::ring_switch::ring_target(&claim.values, f, g);
        scale *= lambda;
    }
    let terminal = sumcheck::verify(transcript, target, layout.word_vars(), 2)?;
    let value = transcript.next_scalar()?;
    let mut weight = ZERO;
    scale = ONE;
    for claim in &claims {
        for (factor, point) in &claim.terms {
            if *factor == ZERO {
                continue;
            }
            let mut factor = *factor;
            let mut powers = point.clone();
            for &coefficient in &coefficients {
                let mut term = coefficient * factor;
                for (p, &r) in powers.iter_mut().zip(&terminal.point) {
                    term *= ONE + *p + r;
                    *p = p.square();
                }
                weight += scale * term;
                factor = factor.square();
            }
        }
        scale *= lambda;
    }
    require(terminal.value == value * weight, "batched ring switch")?;
    Ok(EvaluationClaim {
        point: terminal.point,
        value,
    })
}
