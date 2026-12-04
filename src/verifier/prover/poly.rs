//! Polynomial messages in the donor's field representation. The quadratic
//! products and folds use the PCS adjacent-pair kernels.
use super::*;
use crate::kernels::sumcheck::{fold_adjacent, product_round};
pub(super) fn fold(v: &mut Vec<F128>, r: F128) {
    if v.len() <= 1 {
        return;
    }
    let mut out = vec![F128::ZERO; v.len() / 2];
    // Same adjacent-pair jobs as WHIR. Split only at pair boundaries.
    parallel::chunks_mut(&mut out, 4096, |i, dst| {
        let start = 8192 * i;
        fold_adjacent(dst, &v[start..start + 2 * dst.len()], r);
    });
    *v = out;
}
pub(super) fn product(
    ps: &mut ProverState,
    mut left: Vec<F128>,
    mut right: Vec<F128>,
) -> (Vec<F128>, F128, F128) {
    debug_assert_eq!(left.len(), right.len());
    let mut point = vec![];
    while left.len() > 1 {
        let msg = if left.len() <= 8192 {
            product_round(&left, &right)
        } else {
            parallel::map_reduce(
                left.len().div_ceil(8192),
                || [F128::ZERO; 3],
                |i| {
                    let start = i * 8192;
                    let end = left.len().min(start + 8192);
                    product_round(&left[start..end], &right[start..end])
                },
                |a, b| std::array::from_fn(|j| a[j] + b[j]),
            )
        };
        ps.add_round_poly(&msg, false);
        let r = ps.sample();
        point.push(r);
        fold(&mut left, r);
        fold(&mut right, r);
    }
    (point, left[0], right[0])
}
pub(super) fn many_products(
    ps: &mut ProverState,
    tables: &mut [(Vec<F128>, Vec<F128>)],
) -> Vec<F128> {
    let mut out = vec![];
    while tables[0].0.len() > 1 {
        let mut msg = [F128::ZERO; 3];
        for (a, b) in &*tables {
            let m = product_round(a, b);
            msg[0] += m[0];
            msg[2] += m[2];
        }
        ps.add_round_poly(&msg, false);
        let r = ps.sample();
        out.push(r);
        for (a, b) in &mut *tables {
            fold(a, r);
            fold(b, r);
        }
    }
    out
}
pub(super) fn dot(a: &[F128], b: &[F128]) -> F128 {
    a.iter()
        .zip(b)
        .fold(primitives::field::F128Unreduced::ZERO, |v, (&x, &y)| {
            v ^ x.mul_unreduced(y)
        })
        .reduce()
}
