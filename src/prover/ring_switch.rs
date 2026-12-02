//! Completed ring switch on an implicitly padded rectangular packed-word oracle.

use super::padded::PaddedPolynomial;
use super::sumcheck::{Weight, prove_product};
use super::{Execution, ProverState, eq_index, native_point, scalar};
use crate::claims::{EvaluationClaim, SliceClaim};
use crate::description::Layout;
use crate::kernels::ring_map::{RingFold, apply_map, coordinate_basis};
use primitives::field::F128;
use primitives::multilinear::eq_table;

struct RingWeight {
    images: [F128; 128],
    fold: RingFold,
    point: Vec<F128>,
    low: Vec<F128>,
    bound: usize,
}
impl RingWeight {
    fn new(point: Vec<F128>, challenges: &[F128; 16]) -> Self {
        Self::scaled(point, F128::ONE, challenges)
    }

    fn scaled(point: Vec<F128>, factor: F128, challenges: &[F128; 16]) -> Self {
        let images = std::array::from_fn(|b| apply_map(factor * coordinate_basis(b), challenges));
        let low = eq_table(&point[..point.len().min(8)]);
        Self {
            fold: RingFold::new(&images),
            images,
            point,
            low,
            bound: 0,
        }
    }
}
impl Weight for RingWeight {
    fn message_span(&self) -> tracing::Span {
        tracing::info_span!("Ring sumcheck messages")
    }
    fn witness_fold_span(&self) -> tracing::Span {
        tracing::info_span!("Ring witness folds")
    }
    fn weight_fold_span(&self) -> tracing::Span {
        tracing::info_span!("Ring weight folds")
    }
    fn at(&self, index: usize) -> F128 {
        let mut value = [F128::ZERO];
        self.fill(index, &mut value);
        value[0]
    }
    fn fill(&self, start: usize, out: &mut [F128]) {
        out.fill(F128::ZERO);
        let bits = self.low.len().ilog2() as usize;
        let high = &self.point[self.bound + bits..];
        let mut done = 0;
        while done < out.len() {
            let index = start + done;
            let lo = index & (self.low.len() - 1);
            let n = (self.low.len() - lo).min(out.len() - done);
            self.fold.fold_products(
                &self.low[lo..lo + n],
                eq_index(high, index >> bits),
                &mut out[done..done + n],
            );
            done += n;
        }
    }
    fn bind(&mut self, r: F128) {
        let basis = std::array::from_fn::<_, 128, _>(coordinate_basis);
        let mut images = [F128::ZERO; 128];
        self.fold
            .fold_products(&basis, self.point[self.bound], &mut images);
        for (out, &old) in images.iter_mut().zip(&self.images) {
            *out += (F128::ONE + r) * old;
        }
        self.images = images;
        self.fold = RingFold::new(&self.images);
        self.bound += 1;
        let remaining = &self.point[self.bound..];
        self.low = eq_table(&remaining[..remaining.len().min(8)]);
    }
}

pub(crate) fn prove(
    ps: &mut ProverState,
    layout: &Layout,
    execution: &Execution,
    claim: &SliceClaim,
) -> EvaluationClaim {
    ps.grind(leanvm_verifier::BATCH_GRINDING_BITS);
    let challenges = std::array::from_fn(|_| ps.sample());
    let word_vars = layout.x - 6;
    let pieces =
        execution
            .components
            .iter()
            .enumerate()
            .flat_map(|(c, state)| {
                state.instances.iter().enumerate().map(move |(i, witness)| {
                    ((((c << layout.y) + i) << word_vars), witness.words())
                })
            });
    let mut witness = tracing::info_span!("Ring witness preparation")
        .in_scope(|| PaddedPolynomial::from_words(layout.word_vars(), pieces));
    let mut weight = tracing::info_span!("Ring weight preparation")
        .in_scope(|| RingWeight::new(native_point(&claim.point), &challenges));
    let (point, value) = prove_product(ps, &mut witness, &mut weight);
    ps.add_scalar(value);
    EvaluationClaim {
        point: point.into_iter().map(scalar).collect(),
        value: scalar(value),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::multilinear::interp;

    #[test]
    fn map_folds_match_independent_frobenius_weights_after_every_binding() {
        let challenges =
            std::array::from_fn(|i| F128::new((17 * i + 3) as u64, (11 * i + 7) as u64));
        let coefficients = leanvm_verifier::ring_switch::ring_coefficients(
            &challenges[..8]
                .iter()
                .copied()
                .map(scalar)
                .collect::<Vec<_>>(),
            &challenges[8..]
                .iter()
                .copied()
                .map(scalar)
                .collect::<Vec<_>>(),
        )
        .into_iter()
        .map(super::super::native)
        .collect::<Vec<_>>();
        for variables in [0usize, 1, 4, 9] {
            for special in [false, true] {
                let point = (0..variables)
                    .map(|i| {
                        if special && i < 2 {
                            if i == 0 { F128::ZERO } else { F128::ONE }
                        } else {
                            F128::new((29 * i + 5) as u64, (31 * i + 13) as u64)
                        }
                    })
                    .collect::<Vec<_>>();
                let factor = if special {
                    F128::new(71, 73)
                } else {
                    F128::ONE
                };
                let mut weight = RingWeight::scaled(point.clone(), factor, &challenges);
                let mut dense = (0..1 << variables)
                    .map(|i| {
                        let mut power = factor * eq_index(&point, i);
                        coefficients
                            .iter()
                            .map(|&c| {
                                let v = c * power;
                                power = power.square();
                                v
                            })
                            .sum::<F128>()
                    })
                    .collect::<Vec<_>>();
                for round in 0..=variables {
                    for start in (0..dense.len()).step_by(61) {
                        let n = (dense.len() - start).min(61);
                        let mut actual = vec![F128::ONE; n];
                        weight.fill(start, &mut actual);
                        assert_eq!(
                            actual,
                            dense[start..start + n],
                            "variables={variables} round={round} start={start}"
                        );
                    }
                    if round == variables {
                        break;
                    }
                    let r = match round % 3 {
                        0 => F128::ZERO,
                        1 => F128::ONE,
                        _ => F128::new(53, 59),
                    };
                    weight.bind(r);
                    dense = dense
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .map(|p| interp(p[0], p[1], r))
                        .collect();
                }
            }
        }
        let point = vec![F128::new(61, 67); 48];
        let weight = RingWeight::new(point, &challenges);
        assert_eq!(weight.low.len(), 256);
        let mut out = [F128::ZERO; 65];
        weight.fill((1usize << 40) + 253, &mut out);
        assert!(out.iter().any(|&v| v != F128::ZERO));
    }
}
