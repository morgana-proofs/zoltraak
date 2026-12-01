//! Cross-field ring-switch input: authenticate the 64 A-valued bit slices,
//! then reduce them directly against the existing packed-word oracle.
//!
//! No native WitnessClaim or per-bit coefficient table is constructed. The
//! isomorphism here identifies source-field arithmetic inside the ring map;
//! it is not a separate claim reduction or transcript stage.

use super::basis::convert;
#[cfg(feature = "prover")]
use crate::E;
use crate::Result;
use crate::claims::RingClaim;
use crate::description::Layout;
use crate::transcript::{ONE, ZERO};
use flock_core::field::F128;
use flock_core::lincheck::QuirkyPoint;

pub(crate) struct Claim {
    component: usize,
    count: usize,
    point: QuirkyPoint,
    value: F128,
}

fn eq_index(point: &[F128], index: usize) -> F128 {
    point.iter().enumerate().fold(F128::ONE, |v, (b, &r)| {
        v * if index >> b & 1 == 1 {
            r
        } else {
            F128::ONE + r
        }
    })
}

impl Claim {
    pub(super) fn new(component: usize, count: usize, point: QuirkyPoint, value: F128) -> Self {
        Self {
            component,
            count,
            point,
            value,
        }
    }

    fn missing(&self) -> F128 {
        F128::ONE + (0..self.count).fold(F128::ZERO, |v, i| v + eq_index(&self.point.x_outer, i))
    }

    fn finish(&self, layout: &Layout, slices: &[F128; 64]) -> Result<RingClaim> {
        let expected = slices
            .iter()
            .zip(self.point.z_skip.weights(6))
            .fold(F128::ZERO, |v, (&s, w)| v + s * w);
        crate::error::require(expected == self.value, "Flock ring-switch slices")?;
        let word_vars = layout.x - 6;
        let mut word = self
            .point
            .x_inner_rest
            .iter()
            .copied()
            .map(convert)
            .collect::<Vec<_>>();
        crate::error::require(word.len() <= word_vars, "Flock ring-switch word dimension")?;
        word.resize(word_vars, ZERO);
        let mut active = word.clone();
        active.extend(
            self.point
                .x_outer
                .iter()
                .take(layout.y)
                .copied()
                .map(convert),
        );
        active.resize(word_vars + layout.y, ZERO);
        active.extend((0..layout.z).map(|b| {
            if self.component >> b & 1 == 1 {
                ONE
            } else {
                ZERO
            }
        }));
        let scale = self
            .point
            .x_outer
            .iter()
            .skip(layout.y)
            .fold(F128::ONE, |v, &r| v * (F128::ONE + r));
        let mut first = word;
        first.resize(word_vars + layout.y, ZERO);
        first.extend((0..layout.z).map(|b| {
            if self.component >> b & 1 == 1 {
                ONE
            } else {
                ZERO
            }
        }));
        Ok(RingClaim {
            values: slices.map(convert),
            terms: vec![(convert(scale), active), (convert(self.missing()), first)],
        })
    }
}

#[cfg(feature = "prover")]
pub(crate) fn prove(
    transcript: &mut crate::prover::ProverState,
    layout: &Layout,
    execution: &crate::prover::Execution,
    claims: &[Claim],
) -> Result<Vec<RingClaim>> {
    let _span = tracing::info_span!("Flock witness slices").entered();
    claims
        .iter()
        .map(|claim| {
            let mut slices = [F128::ZERO; 64];
            let missing = claim.missing();
            for (i, witness) in execution.components[claim.component]
                .instances
                .iter()
                .enumerate()
            {
                let instance =
                    eq_index(&claim.point.x_outer, i) + if i == 0 { missing } else { F128::ZERO };
                for (j, word) in witness.words().iter().enumerate() {
                    let weight = instance * eq_index(&claim.point.x_inner_rest, j);
                    let mut bits = word.0;
                    while bits != 0 {
                        let bit = bits.trailing_zeros() as usize;
                        slices[bit] += weight;
                        bits &= bits - 1;
                    }
                }
            }
            let result = claim.finish(layout, &slices)?;
            for s in slices {
                // Serialize in the source basis; the transcript merely binds bytes.
                transcript.add_scalar(crate::prover::native(E::new(s.lo, s.hi)));
            }
            Ok(result)
        })
        .collect()
}

pub(crate) fn verify(
    transcript: &mut crate::transcript::ProofTranscript,
    layout: &Layout,
    claims: &[Claim],
) -> Result<Vec<RingClaim>> {
    claims
        .iter()
        .map(|claim| {
            let mut slices = [F128::ZERO; 64];
            for s in &mut slices {
                let value = transcript.next_scalar()?;
                *s = F128::new(value.c0, value.c1);
            }
            claim.finish(layout, &slices)
        })
        .collect()
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use flock_core::lincheck::SkipPoint;

    #[test]
    fn cross_field_weights_include_duplicate_padding_and_component_coordinates() {
        let built = crate::compiler::ComponentBuilder::new(0, 1).finish();
        let program = crate::Program {
            version: crate::PROTOCOL_VERSION,
            entry: 0,
            components: vec![built.component],
        };
        let statement = crate::Statement {
            counts: vec![1],
            public_input: vec![0],
            initial_ram: vec![],
            final_ram: vec![],
            read_once: vec![],
            log_inv_rate: 1,
        };
        let mut layout = crate::description::ProgramLayout::new(&program)
            .unwrap()
            .layout(&statement)
            .unwrap();
        layout.x = 9;
        layout.y = 2;
        layout.z = 2;
        let point = QuirkyPoint {
            z_skip: SkipPoint::Phi8(F128::new(13, 17)),
            x_inner_rest: vec![F128::new(19, 23), F128::new(29, 31)],
            x_outer: vec![F128::new(37, 41), F128::new(43, 47), F128::new(53, 59)],
        };
        let mut claim = Claim::new(2, 3, point, F128::ZERO);
        let mut slices = [F128::ZERO; 64];
        for i in 0..3 {
            for word in 0..3 {
                let packed = (0xdeadbeef12345678u64).rotate_left((i * 7 + word * 3) as u32);
                let instance = eq_index(&claim.point.x_outer, i)
                    + if i == 0 { claim.missing() } else { F128::ZERO };
                let weight = instance * eq_index(&claim.point.x_inner_rest, word);
                for (bit, slice) in slices.iter_mut().enumerate() {
                    if packed >> bit & 1 == 1 {
                        *slice += weight;
                    }
                }
            }
        }
        claim.value = slices
            .iter()
            .zip(claim.point.z_skip.weights(6))
            .fold(F128::ZERO, |v, (&s, w)| v + s * w);
        let ring = claim.finish(&layout, &slices).unwrap();
        for component in 0..4 {
            for instance in 0..3 {
                for word in 0..8 {
                    let index = word + (instance << 3) + (component << 5);
                    let actual = ring.terms.iter().fold(ZERO, |v, (scale, point)| {
                        v + *scale * crate::transcript::eq_index(point, index)
                    });
                    let expected = if component == 2 && word < 4 {
                        let scale = eq_index(&claim.point.x_outer, instance)
                            + if instance == 0 {
                                claim.missing()
                            } else {
                                F128::ZERO
                            };
                        convert(scale * eq_index(&claim.point.x_inner_rest, word))
                    } else {
                        ZERO
                    };
                    assert_eq!(actual, expected);
                }
            }
        }
        claim.value += F128::ONE;
        assert!(claim.finish(&layout, &slices).is_err());
    }
}
