//! Express Flock quirky evaluations as A-valued Boolean witness functionals.

use crate::description::Layout;
use crate::transcript::{ONE, ZERO, eq_index};
use crate::{E, Result};
use flock_core::field::F128;
use flock_core::lincheck::QuirkyPoint;

// Flock and the RCS use identical GHASH coordinates. This only changes Rust types.
fn scalar(value: F128) -> E {
    E::new(value.lo, value.hi)
}

struct Point {
    word: Vec<E>,
    instance: Vec<E>,
    weights: Vec<E>,
}

fn point(claim: &QuirkyPoint) -> Point {
    Point {
        word: claim.x_inner_rest.iter().copied().map(scalar).collect(),
        instance: claim.x_outer.iter().copied().map(scalar).collect(),
        weights: claim.z_skip.weights(6).into_iter().map(scalar).collect(),
    }
}

fn claims(
    layout: &Layout,
    component: usize,
    count: usize,
    words: usize,
    point: &Point,
    original: E,
    total: E,
) -> Vec<crate::witness_claim::WitnessClaim<E>> {
    use crate::witness_claim::{InstanceWeight, WitnessClaim};
    let mut weights = vec![Vec::new(); 1usize << layout.z];
    // Program component count can be smaller than its power-of-two dimension.
    // The caller trims these vectors before the common binding reduction.
    weights[component] = (0..words)
        .flat_map(|word| {
            let scale = eq_index(&point.word, word);
            point.weights.iter().map(move |&bit| scale * bit)
        })
        .collect();
    let variables = crate::description::ceil_log(count);
    let mut active = InstanceWeight::equality(&point.instance[..variables], ONE);
    active.scale = point.instance[variables..]
        .iter()
        .fold(ONE, |v, &r| v * (ONE + r));
    let inactive = ONE + (0..count).fold(ZERO, |v, i| v + eq_index(&point.instance, i));
    let absent = InstanceWeight {
        head: vec![ZERO],
        tail: Vec::new(),
        scale: ONE,
        shift: None,
    };
    let mut instances = vec![absent.clone(); weights.len()];
    instances[component] = active;
    let first = WitnessClaim {
        value: original,
        weights: weights.clone(),
        instances,
    };
    let mut instances = vec![absent; weights.len()];
    instances[component] = InstanceWeight {
        head: vec![ONE],
        tail: Vec::new(),
        scale: inactive,
        shift: None,
    };
    vec![
        first,
        WitnessClaim {
            value: total + original,
            weights,
            instances,
        },
    ]
}

#[cfg(feature = "prover")]
pub(super) fn prove(
    transcript: &mut crate::prover::ProverState,
    layout: &Layout,
    component: usize,
    claim: &QuirkyPoint,
    value: F128,
    witnesses: &[Box<dyn crate::prover::ComponentWitness>],
) -> Result<Vec<crate::witness_claim::WitnessClaim<primitives::field::F128>>> {
    let point = point(claim);
    let mut original = ZERO;
    for (instance, witness) in witnesses.iter().enumerate() {
        let instance_weight = eq_index(&point.instance, instance);
        for (word, packed) in witness.words().iter().enumerate() {
            let scale = instance_weight * eq_index(&point.word, word);
            let mut bits = packed.0;
            while bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                original += scale * point.weights[bit];
                bits &= bits - 1;
            }
        }
    }
    transcript.add_scalar(crate::prover::native(original));
    Ok(claims(
        layout,
        component,
        witnesses.len(),
        witnesses[0].words().len(),
        &point,
        original,
        scalar(value),
    )
    .into_iter()
    .map(|claim| {
        use crate::prover::native;
        crate::witness_claim::WitnessClaim {
            value: native(claim.value),
            weights: claim
                .weights
                .into_iter()
                .map(|w| w.into_iter().map(native).collect())
                .collect(),
            instances: claim
                .instances
                .into_iter()
                .map(|h| crate::witness_claim::InstanceWeight {
                    head: h.head.into_iter().map(native).collect(),
                    tail: h.tail.into_iter().map(native).collect(),
                    scale: native(h.scale),
                    shift: h.shift,
                })
                .collect(),
        }
    })
    .collect())
}

pub(super) fn verify(
    transcript: &mut crate::transcript::ProofTranscript,
    layout: &Layout,
    component: usize,
    count: usize,
    words: usize,
    claim: &QuirkyPoint,
    value: F128,
) -> Result<Vec<crate::witness_claim::WitnessClaim<E>>> {
    let point = point(claim);
    let original = transcript.next_scalar()?;
    Ok(claims(
        layout,
        component,
        count,
        words,
        &point,
        original,
        scalar(value),
    ))
}
