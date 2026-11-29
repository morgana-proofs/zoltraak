//! Access to the existing product reduction for the comparison harness.

use super::ProverState;
use primitives::field::F128;

pub fn product_gkr(
    variables: usize,
    leaves: [Vec<F128>; 2],
    ones: [Vec<std::ops::Range<usize>>; 2],
    transcript: &mut ProverState,
) -> (Vec<F128>, [F128; 2]) {
    crate::kernels::product_gkr::prove_products(variables, leaves, ones, transcript)
}
