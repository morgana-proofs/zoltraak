//! Sparse storage around the donor's round-message kernels.

use super::{ProverState, padded::PaddedPolynomial};
use crate::kernels::sumcheck::product_round;
use primitives::field::F128;

pub trait Weight: Sync {
    fn message_span(&self) -> tracing::Span {
        tracing::info_span!("Product messages")
    }
    fn witness_fold_span(&self) -> tracing::Span {
        tracing::info_span!("Product witness folds")
    }
    fn weight_fold_span(&self) -> tracing::Span {
        tracing::info_span!("Product weight folds")
    }
    /// True partially bound multilinear, including values outside witness support.
    fn at(&self, index: usize) -> F128;
    fn fill(&self, start: usize, out: &mut [F128]) {
        for (i, out) in out.iter_mut().enumerate() {
            *out = self.at(start + i);
        }
    }
    fn bind(&mut self, r: F128);
}

const WINDOW: usize = 256;

pub fn prove_product(
    ps: &mut ProverState,
    f: &mut PaddedPolynomial,
    weight: &mut impl Weight,
) -> (Vec<F128>, F128) {
    let mut point = Vec::with_capacity(f.variables);
    while f.variables > 0 {
        let tasks = f
            .pairs()
            .into_iter()
            .flat_map(|range| {
                (range.start..range.end)
                    .step_by(WINDOW / 2)
                    .map(move |start| (start, (range.end - start).min(WINDOW / 2)))
            })
            .collect::<Vec<_>>();
        let message_span = weight.message_span().entered();
        let coefficients = parallel::map_reduce_with_state(
            tasks.len(),
            || Box::new(([F128::ZERO; WINDOW], [F128::ZERO; WINDOW])),
            || [F128::ZERO; 3],
            |scratch, coefficients, task| {
                let (a, b) = scratch.as_mut();
                let (start, n) = tasks[task];
                f.fill(2 * start, &mut a[..2 * n]);
                weight.fill(2 * start, &mut b[..2 * n]);
                let message = product_round(&a[..2 * n], &b[..2 * n]);
                for (out, value) in coefficients.iter_mut().zip(message) {
                    *out += value;
                }
            },
            |a, b| std::array::from_fn(|i| a[i] + b[i]),
        );
        drop(message_span);
        ps.add_round_poly(&coefficients, false);
        let r = ps.sample();
        point.push(r);
        weight.witness_fold_span().in_scope(|| f.bind(r));
        weight.weight_fold_span().in_scope(|| weight.bind(r));
    }
    (point, f.value(0))
}
