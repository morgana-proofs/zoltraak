//! Convert Flock's quirky Boolean witness claims to the existing packed PCS field.

use crate::description::Layout;
use crate::transcript::{ONE, ZERO, eq_index};
use crate::{E, Result};
use flock_core::field::F128;
use flock_core::lincheck::QuirkyPoint;

/// A root of x^128 + x^7 + x^2 + x + 1 in the LeanVM extension field.
/// Mapping the polynomial generator to this root defines the field isomorphism.
const ROOT: E = E::new(18291898673979204436, 9663444749980724379);

pub(super) fn convert(value: F128) -> E {
    static BASIS: std::sync::OnceLock<[E; 128]> = std::sync::OnceLock::new();
    let basis = BASIS.get_or_init(|| {
        let mut power = ONE;
        std::array::from_fn(|_| {
            let current = power;
            power *= ROOT;
            current
        })
    });
    let mut result = ZERO;
    for (limb, offset) in [(value.lo, 0), (value.hi, 64)] {
        let mut remaining = limb;
        while remaining != 0 {
            let bit = remaining.trailing_zeros() as usize;
            result += basis[offset + bit];
            remaining &= remaining - 1;
        }
    }
    result
}

struct Point {
    word: Vec<E>,
    instance: Vec<E>,
    weights: Vec<E>,
}

fn point(claim: &QuirkyPoint) -> Point {
    Point {
        word: claim.x_inner_rest.iter().copied().map(convert).collect(),
        instance: claim.x_outer.iter().copied().map(convert).collect(),
        weights: claim.z_skip.weights(6).into_iter().map(convert).collect(),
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
        convert(value),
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
        convert(value),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn polynomial_basis_map_preserves_field_operations() {
        let mut power = ONE;
        let mut polynomial = ZERO;
        for degree in 0..=128 {
            if [0, 1, 2, 7, 128].contains(&degree) {
                polynomial += power;
            }
            power *= ROOT;
        }
        assert_eq!(polynomial, ZERO);
        for (a, b) in [
            (
                F128::new(0x123456789abcdef, 0xfedcba987654321),
                F128::new(0xdeadbeef, 0xabcdef),
            ),
            (F128::new(0, 1), F128::new(u64::MAX, u64::MAX)),
        ] {
            assert_eq!(convert(a + b), convert(a) + convert(b));
            assert_eq!(convert(a * b), convert(a) * convert(b));
        }
    }
}
