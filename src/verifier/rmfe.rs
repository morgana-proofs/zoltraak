//! Shared RMFE weights for Boolean R1CS and Keccak.
use crate::{
    E,
    transcript::{ONE, eq_index, prefix_weight},
};
use leanvm_verifier::keccak::{EMBED_BITS, PRODUCT_BITS, RMFE_EMBED, RMFE_PROJECT};

pub fn projection_weights(mu: &[E; 16]) -> Vec<E> {
    (0..PRODUCT_BITS)
        .map(|bit| {
            E::sum(
                (0..16)
                    .filter(|&i| RMFE_PROJECT[i] >> bit & 1 == 1)
                    .map(|i| mu[i]),
            )
        })
        .collect()
}

pub fn embedding_weights(s: E) -> [E; 16] {
    let mut powers = [ONE; EMBED_BITS];
    for i in 1..EMBED_BITS {
        powers[i] = powers[i - 1] * s;
    }
    std::array::from_fn(|i| {
        E::sum(
            (0..EMBED_BITS)
                .filter(|b| RMFE_EMBED[i] >> b & 1 == 1)
                .map(|b| powers[b]),
        )
    })
}
pub const PROJECTION_DEGREE: u128 = (PRODUCT_BITS - 1) as u128;
/// Sum the RMFE weights of the first `n` instances at a point on groups of sixteen.
pub fn active_weight(mu: &[E; 16], point: &[E], n: usize) -> E {
    let (whole, tail) = (n / 16, n % 16);
    let mut value = E::sum(*mu) * prefix_weight(point, whole);
    if tail != 0 {
        value += eq_index(point, whole) * E::sum(mu[..tail].iter().copied());
    }
    value
}
