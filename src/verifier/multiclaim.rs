//! Reduce product and Boolean linear claims to one opening of the 64 bit slices.

use super::coefficients::{Coefficients, WordQuery};
use super::sumcheck;
use crate::claims::SliceClaim;
use crate::description::Layout;
use crate::error::require;
use crate::transcript::{ONE, ProofTranscript, ZERO, dot, eq_kernel, grinding_bits};
use crate::witness_claim::InstanceWeight;
use crate::{E, Result};

/// Claimed value of a public linear functional on committed component bits.
pub struct OpeningClaim<'a> {
    pub value: E,
    pub(crate) coefficients: Vec<Option<Coefficients<'a>>>,
    pub(crate) instances: Vec<InstanceWeight<E>>,
}

impl OpeningClaim<'_> {
    pub fn has_component(&self, component: usize) -> bool {
        self.coefficients[component].is_some()
    }
}

/// Batch the incoming linear functionals and reduce them to 64 bit slices at
/// one common point. Ring switching, jagged reduction and PCS authenticate it.
pub fn reduce(
    transcript: &mut ProofTranscript,
    claims: &[OpeningClaim<'_>],
    layout: &Layout,
) -> Result<SliceClaim> {
    reduce_inner(
        transcript,
        claims,
        layout,
        #[cfg(feature = "flock")]
        None,
    )
}

#[cfg(feature = "flock")]
pub(crate) fn reduce_ports(
    transcript: &mut ProofTranscript,
    claims: &[OpeningClaim<'_>],
    ports: &crate::flock::reduction::PortLayout,
) -> Result<SliceClaim> {
    reduce_inner(transcript, claims, &ports.layout, Some(&ports.inverse))
}

fn reduce_inner(
    transcript: &mut ProofTranscript,
    claims: &[OpeningClaim<'_>],
    layout: &Layout,
    #[cfg(feature = "flock")] mapping: Option<&[Vec<usize>]>,
) -> Result<SliceClaim> {
    let _span = super::profile::span!("Verify multiclaim reduction");
    transcript.grind_check(grinding_bits(claims.len().saturating_sub(1) as u128))?;
    let lambda = transcript.sample();
    let mut scale = ONE;
    let scales = claims
        .iter()
        .map(|_| {
            let s = scale;
            scale *= lambda;
            s
        })
        .collect::<Vec<_>>();
    let value = claims
        .iter()
        .zip(&scales)
        .fold(ZERO, |v, (c, &s)| v + s * c.value);
    let instance = sumcheck::verify(transcript, value, layout.y, 2)?;
    let word_vars = layout.x - 6;
    let terminal = sumcheck::verify(transcript, instance.value, word_vars + layout.z, 2)?;
    let values: [E; 64] = transcript.next_scalars(64)?.try_into().unwrap();
    let _weights = super::profile::span!("Verify multiclaim coefficient evaluation");
    let equality_span = super::profile::span!("Verify multiclaim equality tables");
    let words = WordQuery::new(&terminal.point[..word_vars]);
    let components = eq_kernel(&terminal.point[word_vars..]);
    drop(equality_span);
    let mut weights = [ZERO; 64];
    let mut packed = ZERO;
    for (claim, &scale) in claims.iter().zip(&scales) {
        for (c, row) in claim.coefficients.iter().enumerate() {
            let Some(row) = row else { continue };
            let factor_span = super::profile::span!("Verify multiclaim instance factors");
            let scale = scale * components[c] * claim.instances[c].evaluate(&instance.point, ONE);
            drop(factor_span);
            #[cfg(feature = "flock")]
            if let Some(mapping) = mapping {
                row.accumulate(&words.mapped(&mapping[c]), scale, &mut weights, &mut packed);
                continue;
            }
            row.accumulate(&words, scale, &mut weights, &mut packed);
        }
    }
    for (b, out) in weights.iter_mut().enumerate() {
        *out += packed * E::from(crate::K(1u64 << b));
    }
    require(
        terminal.value == dot(&values, &weights),
        "multiclaim terminal",
    )?;
    Ok(SliceClaim {
        point: [
            &terminal.point[..word_vars],
            &instance.point,
            &terminal.point[word_vars..],
        ]
        .concat(),
        values,
    })
}
