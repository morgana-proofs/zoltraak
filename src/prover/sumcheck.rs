//! Sparse storage around the donor's round-message kernels.

use super::{ProverState, padded::PaddedPolynomial};
use crate::kernels::sumcheck::product_round;
use primitives::field::F128;

pub trait Weight {
    /// True partially bound multilinear, including values outside witness support.
    fn at(&self, index: usize) -> F128;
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
        let mut coefficients = [F128::ZERO; 3];
        for range in f.pairs() {
            for start in (range.start..range.end).step_by(WINDOW / 2) {
                let n = (range.end - start).min(WINDOW / 2);
                let (mut a, mut b) = ([F128::ZERO; WINDOW], [F128::ZERO; WINDOW]);
                for i in 0..2 * n {
                    a[i] = f.value(2 * start + i);
                    b[i] = weight.at(2 * start + i);
                }
                let message = product_round(&a[..2 * n], &b[..2 * n]);
                for i in 0..3 {
                    coefficients[i] += message[i];
                }
            }
        }
        ps.add_round_poly(&coefficients, false);
        let r = ps.sample();
        point.push(r);
        f.bind(r);
        weight.bind(r);
    }
    (point, f.value(0))
}
