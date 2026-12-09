//! Shared RMFE weights for Boolean R1CS and Keccak.
use crate::{
    transcript::{eq_index, prefix_weight},
    verifier::protocol::Scalar,
};
use leanvm_verifier::keccak::{EMBED_BITS, PRODUCT_BITS, RMFE_EMBED, RMFE_PROJECT};

pub fn projection_weights<F: Scalar>(mu: &[F; 16]) -> Vec<F> {
    (0..PRODUCT_BITS)
        .map(|bit| {
            (0..16)
                .filter(|&i| RMFE_PROJECT[i] >> bit & 1 == 1)
                .map(|i| mu[i])
                .sum::<F>()
        })
        .collect()
}

pub fn embedding_weights<F: Scalar>(s: F) -> [F; 16] {
    let mut powers = [F::ONE; EMBED_BITS];
    for i in 1..EMBED_BITS {
        powers[i] = powers[i - 1] * s;
    }
    std::array::from_fn(|i| {
        (0..EMBED_BITS)
            .filter(|b| RMFE_EMBED[i] >> b & 1 == 1)
            .map(|b| powers[b])
            .sum::<F>()
    })
}
pub const PROJECTION_DEGREE: u128 = (PRODUCT_BITS - 1) as u128;
/// Sum the RMFE weights of the first `n` instances at a point on groups of sixteen.
pub fn active_weight<F: Scalar>(mu: &[F; 16], point: &[F], n: usize) -> F {
    let (whole, tail) = (n / 16, n % 16);
    let mut value = (*mu).into_iter().sum::<F>() * prefix_weight(point, whole);
    if tail != 0 {
        value += eq_index(point, whole) * mu[..tail].iter().copied().sum::<F>();
    }
    value
}
