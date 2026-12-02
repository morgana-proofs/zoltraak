//! Translate two upstream union claims to the existing RCS witness binding.

use crate::transcript::{ONE, ZERO, eq_index};
#[cfg(test)]
use crate::witness_claim::{InstanceWeight, WitnessClaim};
use crate::{E, Program};
#[cfg(test)]
use flock_core::checks::Layout;
use flock_core::{field::F128, proof::ZClaim};

/// Captured lincheck stripes and addressing for a component in its shared group.
/// Undeclared rows in each group are zero.
#[cfg(feature = "prover")]
pub(crate) struct PackedComponent {
    pub bytes: std::sync::Arc<Vec<u8>>,
    pub first: usize,
    pub column: usize,
    pub union_bits: usize,
}
#[cfg(feature = "prover")]
pub(crate) struct PackedWitness(pub Vec<Option<PackedComponent>>);
#[cfg(feature = "prover")]
impl PackedComponent {
    pub fn byte_column(&self, group: usize, word: usize) -> Option<&[u8]> {
        let start = group * self.union_bits + self.column + 64 * word;
        self.bytes.get(start..start + 64)
    }
}

pub(super) fn word_claim(
    program: &Program,
    layout: &flock_core::checks_grouped::GroupedLayout,
    claim: &ZClaim,
    slices: [E; 64],
) -> super::reduction::WordClaim {
    let p = &claim.point;
    let row_log = layout.rows().ilog2() as usize;
    let bit6 = scalar(p.x_inner_rest[0]);
    let outer = p.x_outer[..row_log]
        .iter()
        .copied()
        .map(scalar)
        .collect::<Vec<_>>();
    let instance = crate::transcript::eq_kernel(&outer);
    let columns = p.x_outer[row_log..]
        .iter()
        .copied()
        .map(scalar)
        .collect::<Vec<_>>();
    let mut words = program
        .components
        .iter()
        .map(|c| vec![ZERO; c.witness_words as usize])
        .collect::<Vec<_>>();
    let mut instances = vec![Vec::new(); program.components.len()];
    let mut starts = vec![0; program.components.len()];
    for part in layout.parts() {
        starts[part.component] = part.first;
        let low = part.k_log - 7;
        let factor = eq_index(&columns[low..], part.offset >> part.k_log);
        for (word, w) in words[part.component].iter_mut().enumerate() {
            *w = factor
                * eq_index(&columns[..low], word / 2)
                * if word % 2 == 0 { ONE + bit6 } else { bit6 };
        }
        instances[part.component] = instance[part.first..part.first + part.count].to_vec();
    }
    super::reduction::WordClaim {
        words,
        instances,
        slices,
        row_point: Some(super::reduction::RowPoint {
            point: outer,
            starts,
        }),
    }
}

#[cfg(test)]
pub(super) fn translate_grouped(
    program: &Program,
    layout: &flock_core::checks_grouped::GroupedLayout,
    claim: &ZClaim,
) -> WitnessClaim<E> {
    let rows = layout.rows();
    let point = &claim.point;
    let bit = point
        .z_skip
        .weights(6)
        .into_iter()
        .map(scalar)
        .collect::<Vec<_>>();
    let bit6 = scalar(point.x_inner_rest[0]);
    let row_log = rows.ilog2() as usize;
    let outer = point.x_outer[..row_log]
        .iter()
        .copied()
        .map(scalar)
        .collect::<Vec<_>>();
    let columns = point.x_outer[row_log..]
        .iter()
        .copied()
        .map(scalar)
        .collect::<Vec<_>>();
    let mut weights = vec![Vec::new(); program.components.len()];
    let absent = InstanceWeight {
        head: vec![ZERO],
        tail: Vec::new(),
        scale: ONE,
        shift: None,
    };
    let mut instances = vec![absent; program.components.len()];
    for part in layout.parts() {
        let low = part.k_log - 7;
        let factor = eq_index(&columns[low..], part.offset >> part.k_log);
        weights[part.component] = (0..program.components[part.component].witness_words as usize)
            .flat_map(|word| {
                let scale = factor
                    * eq_index(&columns[..low], word / 2)
                    * if word % 2 == 0 { ONE + bit6 } else { bit6 };
                bit.iter().map(move |&b| scale * b)
            })
            .collect();
        let mut head = vec![ZERO; part.count.next_power_of_two()];
        for (i, h) in head.iter_mut().take(part.count).enumerate() {
            *h = eq_index(&outer, part.first + i);
        }
        instances[part.component] = InstanceWeight {
            head,
            tail: Vec::new(),
            scale: ONE,
            shift: None,
        };
    }
    WitnessClaim {
        value: scalar(claim.value),
        weights,
        instances,
    }
}

fn scalar(value: F128) -> E {
    E::new(value.lo, value.hi)
}

#[cfg(test)]
pub(super) fn translate(
    program: &Program,
    counts: &[u32],
    layout: &Layout,
    claim: &ZClaim,
) -> WitnessClaim<E> {
    let point = &claim.point;
    let bit = point
        .z_skip
        .weights(6)
        .into_iter()
        .map(scalar)
        .collect::<Vec<_>>();
    let bit6 = scalar(point.x_inner_rest[0]);
    let instance = point.x_outer[..layout.instance_log()]
        .iter()
        .copied()
        .map(scalar)
        .collect::<Vec<_>>();
    let chunk = point.x_outer[layout.instance_log()..]
        .iter()
        .copied()
        .map(scalar)
        .collect::<Vec<_>>();
    let mut weights = vec![Vec::new(); program.components.len()];
    let absent = InstanceWeight {
        head: vec![ZERO],
        tail: Vec::new(),
        scale: ONE,
        shift: None,
    };
    let mut instances = vec![absent; program.components.len()];
    for (component, slot) in layout.slots() {
        let count = counts[component] as usize;
        if count == 0 {
            continue;
        }
        let base_chunk = slot.offset >> (7 + layout.instance_log());
        weights[component] = (0..program.components[component].witness_words as usize)
            .flat_map(|word| {
                let scale = eq_index(&chunk, base_chunk + word / 2)
                    * if word % 2 == 0 { ONE + bit6 } else { bit6 };
                bit.iter().map(move |&b| scale * b)
            })
            .collect();
        let variables = crate::description::ceil_log(count);
        instances[component] = InstanceWeight::equality(&instance[..variables], ONE);
        instances[component].scale = instance[variables..]
            .iter()
            .fold(ONE, |v, &r| v * (ONE + r));
    }
    WitnessClaim {
        value: scalar(claim.value),
        weights,
        instances,
    }
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use crate::compiler::ComponentBuilder;
    use flock_core::{
        checks::Shape,
        lincheck::{QuirkyPoint, SkipPoint},
    };

    #[test]
    fn union_claim_translation_matches_every_live_bit_across_mixed_slots() {
        let program = Program {
            version: crate::PROTOCOL_VERSION,
            entry: 0,
            components: [1, 7, 2]
                .map(|words| ComponentBuilder::new(0, words).finish().component)
                .to_vec(),
        };
        let shapes = program
            .components
            .iter()
            .map(|c| Shape {
                bits: c.witness_words as usize * 64,
                constant: c.witness_words as usize * 64 - 1,
            })
            .collect::<Vec<_>>();
        for counts in [[1u32, 0, 65], [1, 3, 0], [1, 0, 0]] {
            let layout = Layout::new(&shapes, &counts.map(|n| n as usize)).unwrap();
            for boolean in [false, true] {
                let field = |i: usize| {
                    if boolean {
                        F128::new((i % 2) as u64, 0)
                    } else {
                        F128::new(i as u64 + 7, 3 * i as u64 + 11)
                    }
                };
                let claim = ZClaim {
                    value: field(0),
                    point: QuirkyPoint {
                        z_skip: SkipPoint::Phi8(field(1)),
                        x_inner_rest: vec![field(2)],
                        x_outer: (0..layout.m() - 7).map(|i| field(i + 3)).collect(),
                    },
                };
                let translated = translate(&program, &counts, &layout, &claim);
                assert_eq!(translated.value, scalar(claim.value));
                let bit = claim.point.z_skip.weights(6);
                let suffix = claim
                    .point
                    .x_inner_rest
                    .iter()
                    .chain(&claim.point.x_outer)
                    .copied()
                    .map(scalar)
                    .collect::<Vec<_>>();
                for (component, slot) in layout.slots() {
                    if counts[component] == 0 {
                        assert!(translated.weights[component].is_empty());
                        continue;
                    }
                    for instance in 0..counts[component] as usize {
                        for word in 0..program.components[component].witness_words as usize {
                            for b in 0..64 {
                                let address = slot.offset
                                    + ((word / 2) << (7 + layout.instance_log()))
                                    + (instance << 7)
                                    + (word % 2) * 64
                                    + b;
                                let expected =
                                    scalar(bit[address % 64]) * eq_index(&suffix, address >> 6);
                                assert_eq!(
                                    translated.weights[component][64 * word + b]
                                        * translated.instances[component].at(instance, ONE),
                                    expected
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

#[cfg(all(test, feature = "prover"))]
mod grouped_tests {
    use super::*;
    use crate::compiler::ComponentBuilder;
    use flock_core::{
        checks::Shape,
        lincheck::{QuirkyPoint, SkipPoint},
    };
    #[test]
    fn grouped_claims_match_every_bit_with_shared_groups_and_zero_padding() {
        let program = Program {
            version: crate::PROTOCOL_VERSION,
            entry: 0,
            components: [2, 7, 2]
                .map(|w| ComponentBuilder::new(0, w).finish().component)
                .to_vec(),
        };
        let shapes = program
            .components
            .iter()
            .map(|c| Shape {
                bits: c.witness_words as usize * 64,
                constant: (c.witness_words as usize - 1) * 64,
            })
            .collect::<Vec<_>>();
        for counts in [
            [1usize, 0, 65],
            [1, 3, 0],
            [1, 0, 0],
            [3, 5, 17],
            [301, 5, 17],
            [1201, 5, 117],
        ] {
            let layout =
                flock_core::checks_grouped::GroupedLayout::new(&shapes, &counts, &[0, 1, 0])
                    .unwrap();
            for boolean in [false, true] {
                let field = |i: usize| {
                    if boolean {
                        F128::new((i % 2) as u64, 0)
                    } else {
                        F128::new(i as u64 + 7, 3 * i as u64 + 11)
                    }
                };
                let claim = ZClaim {
                    value: field(0),
                    point: QuirkyPoint {
                        z_skip: SkipPoint::Phi8(field(1)),
                        x_inner_rest: vec![field(2)],
                        x_outer: (0..layout.m() - 7).map(|i| field(i + 3)).collect(),
                    },
                };
                let translated = translate_grouped(&program, &layout, &claim);
                let bits = claim
                    .point
                    .z_skip
                    .weights(6)
                    .into_iter()
                    .map(scalar)
                    .collect::<Vec<_>>();
                let suffix = claim
                    .point
                    .x_inner_rest
                    .iter()
                    .chain(&claim.point.x_outer)
                    .copied()
                    .map(scalar)
                    .collect::<Vec<_>>();
                for part in layout.parts() {
                    for i in 0..part.count {
                        let copies = vec![part.first + i];

                        for word in 0..program.components[part.component].witness_words as usize {
                            for bit in 0..64 {
                                let expected = copies
                                    .iter()
                                    .map(|&j| {
                                        let inner = part.offset
                                            + (j / layout.rows()) * (1 << part.k_log)
                                            + 64 * word
                                            + bit;
                                        let address =
                                            (inner / 128 * layout.rows() + j % layout.rows()) * 128
                                                + inner % 128;
                                        bits[bit] * eq_index(&suffix, address >> 6)
                                    })
                                    .fold(ZERO, |a, b| a + b);
                                assert_eq!(
                                    translated.weights[part.component][64 * word + bit]
                                        * translated.instances[part.component].at(i, ONE),
                                    expected,
                                    "c{} i{i} word{word} bit{bit}",
                                    part.component
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}
