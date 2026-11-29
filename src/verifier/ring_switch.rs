//! The donor's ring-switch map on the final packed-input slice claim.

use crate::claims::{LinearClaim, SliceClaim};
use crate::description::Layout;
use crate::transcript::{ONE, ProofTranscript};
use crate::{E, Result};

pub fn from_challenges(layout: &Layout, claim: &SliceClaim, challenges: &[E]) -> LinearClaim {
    let (f, g) = challenges.split_at(8);
    let value = leanvm_verifier::ring_switch::ring_target(&claim.values, f, g);
    let coefficients = leanvm_verifier::ring_switch::ring_coefficients(f, g);
    let mut point = claim.point.clone();
    let word_vars = layout.x - 6;
    let instance_vars = super::gkr::instance_vars(layout);
    let terms = coefficients
        .into_iter()
        .map(|coefficient| {
            // The donor has at least 512 logical instances. Extra high coordinates select zero padding.
            let padding = point[word_vars + layout.y..word_vars + instance_vars]
                .iter()
                .fold(ONE, |a, &r| a * (ONE + r));
            let original = [
                &point[..word_vars + layout.y],
                &point[word_vars + instance_vars..],
            ]
            .concat();
            point.iter_mut().for_each(|x| *x = x.square());
            (coefficient * padding, original)
        })
        .collect();
    LinearClaim { terms, value }
}

pub fn verify(
    transcript: &mut ProofTranscript,
    layout: &Layout,
    claim: &SliceClaim,
) -> Result<LinearClaim> {
    transcript.grind_check(leanvm_verifier::BATCH_GRINDING_BITS)?;
    Ok(from_challenges(layout, claim, &transcript.samples(16)))
}
