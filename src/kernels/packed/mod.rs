//! Packed products and field projections for the tiled prover.
mod column_fold;
pub(crate) use column_fold::BitColumnWeights;
pub(crate) mod groups;
mod products;
pub(crate) use products::products;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
))]
pub(crate) mod clmul;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
))]
pub(crate) mod products_gfni;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
pub(crate) mod table_maps;
use primitives::{field::F128, multilinear::eq_table};
const BLOCK_WORDS: usize = 8;
#[inline(always)]
pub(crate) fn words(block: &[u64], j: usize) -> &[u64; BLOCK_WORDS] {
    block[BLOCK_WORDS * j..][..BLOCK_WORDS].try_into().unwrap()
}

/// Equality weights for a live prefix, including its virtual-zero high coordinates.
pub(crate) fn eq_prefix(point: &[F128], live: usize) -> Vec<F128> {
    if live == 0 {
        return Vec::new();
    }
    let bits = live.next_power_of_two().ilog2() as usize;
    assert!(bits <= point.len());
    let scale = point[bits..]
        .iter()
        .fold(F128::ONE, |a, &r| a * (F128::ONE + r));
    let mut eq = eq_table(&point[..bits]);
    eq.truncate(live);
    if scale != F128::ONE {
        for e in &mut eq {
            *e *= scale;
        }
    }
    eq
}
