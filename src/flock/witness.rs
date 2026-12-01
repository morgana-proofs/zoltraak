//! Express Flock quirky evaluations as A-valued Boolean witness functionals.

use crate::description::Layout;
use crate::transcript::{ONE, ZERO, eq_index, prefix_weight};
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

fn padding_weight(point: &Point, count: usize) -> E {
    ONE + prefix_weight(&point.instance, count)
}

#[cfg(feature = "prover")]
fn real_instance_value(
    point: &Point,
    total: E,
    witnesses: &[Box<dyn crate::prover::ComponentWitness>],
) -> E {
    let padding = padding_weight(point, witnesses.len());
    if padding == ZERO {
        return total;
    }
    let mut first = ZERO;
    for (word, packed) in witnesses[0].words().iter().enumerate() {
        let scale = eq_index(&point.word, word);
        let mut bits = packed.0;
        while bits != 0 {
            let bit = bits.trailing_zeros() as usize;
            first += scale * point.weights[bit];
            bits &= bits - 1;
        }
    }
    // Flock fills every absent instance with a copy of instance zero. Thus
    // total = real + padding * first; addition is subtraction in this field.
    total + padding * first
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
    let inactive = padding_weight(point, count);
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
    let original = real_instance_value(&point, scalar(value), witnesses);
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

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use crate::prover::ComponentWitness;
    use primitives::field::F64;
    use std::{any::Any, cell::Cell, rc::Rc};

    struct CountedWitness {
        words: Vec<F64>,
        reads: Rc<Cell<usize>>,
    }

    impl ComponentWitness for CountedWitness {
        fn words(&self) -> &[F64] {
            self.reads.set(self.reads.get() + 1);
            &self.words
        }

        fn as_any_mut(&mut self) -> &mut dyn Any {
            self
        }
    }

    #[test]
    fn deriving_real_claim_matches_full_padded_sum_and_reads_only_instance_zero() {
        let field = |i: usize| E::new((31 * i + 17) as u64, (19 * i + 7) as u64);
        for (variables, count) in [
            (0, 1),
            (3, 1),
            (3, 3),
            (3, 7),
            (3, 8),
            (5, 9),
            (5, 31),
            (5, 32),
        ] {
            let domain = 1usize << variables;
            for selected in [None, Some(0), Some(domain - 1)] {
                let point = Point {
                    word: (0..3).map(field).collect(),
                    instance: (0..variables)
                        .map(|b| match selected {
                            Some(i) => {
                                if i >> b & 1 == 1 {
                                    ONE
                                } else {
                                    ZERO
                                }
                            }
                            None => field(b + 11),
                        })
                        .collect(),
                    weights: (0..64).map(|b| field(b + 23)).collect(),
                };
                let rows = (0..count)
                    .map(|i| {
                        (0..5)
                            .map(|word| {
                                0xfedc_ba98_7654_3210u64.rotate_left((7 * i + 11 * word) as u32)
                            })
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>();
                // Independent dense oracle over the entire padded domain.
                // Missing instances repeat row zero; missing words are zero.
                let row_value = |row: &[u64]| {
                    row.iter().enumerate().fold(ZERO, |sum, (word, &packed)| {
                        let bits = (0..64)
                            .filter(|&bit| packed >> bit & 1 == 1)
                            .fold(ZERO, |sum, bit| sum + point.weights[bit]);
                        sum + eq_index(&point.word, word) * bits
                    })
                };
                let total = (0..domain).fold(ZERO, |sum, i| {
                    sum + eq_index(&point.instance, i)
                        * row_value(&rows[if i < count { i } else { 0 }])
                });
                let expected = (0..count).fold(ZERO, |sum, i| {
                    sum + eq_index(&point.instance, i) * row_value(&rows[i])
                });
                let padding =
                    (count..domain).fold(ZERO, |sum, i| sum + eq_index(&point.instance, i));
                assert_eq!(padding_weight(&point, count), padding);

                let reads = (0..count)
                    .map(|_| Rc::new(Cell::new(0)))
                    .collect::<Vec<_>>();
                let witnesses = rows
                    .into_iter()
                    .zip(&reads)
                    .map(|(row, reads)| {
                        Box::new(CountedWitness {
                            words: row.into_iter().map(F64).collect(),
                            reads: reads.clone(),
                        }) as Box<dyn ComponentWitness>
                    })
                    .collect::<Vec<_>>();
                assert_eq!(real_instance_value(&point, total, &witnesses), expected);
                assert_eq!(reads[0].get(), usize::from(padding != ZERO));
                assert!(reads[1..].iter().all(|reads| reads.get() == 0));
            }
        }
    }
}
