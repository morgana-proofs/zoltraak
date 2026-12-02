// SPDX-License-Identifier: MIT OR Apache-2.0
//! Extracted from LeanVM 43728bca experimental pcs/ring_switch.rs.
//! The map and batched multiply/BitFold kernel are unchanged.

use primitives::bit_fold::{BLOCK, BitFold};
#[cfg(any(
    not(feature = "flock"),
    all(
        feature = "flock",
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi",
        target_feature = "gfni"
    )
))]
use primitives::field::mul4;
use primitives::field::{F128, xor_into8};

pub(crate) fn coordinate_basis(w: usize) -> F128 {
    F128::from(1u128 << w)
}

pub(crate) fn apply_map(value: F128, challenges: &[F128; 16]) -> F128 {
    let (f, g) = challenges.split_at(8);
    let mut frobenius = value;
    let mut psi = F128::ZERO;
    for &g_b in g {
        psi += g_b * frobenius;
        frobenius = frobenius.square();
    }
    let mut phi = F128::ZERO;
    for &f_p in f {
        phi += f_p * psi;
        for _ in 0..8 {
            psi = psi.square();
        }
    }
    phi
}

pub(crate) struct RingFold {
    fold: BitFold,
    #[cfg(all(
        feature = "flock",
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi",
        target_feature = "gfni"
    ))]
    small: Box<[[F128; 16]; 32]>,
}
impl RingFold {
    pub(crate) fn new(images: &[F128; 128]) -> Self {
        Self {
            fold: BitFold::new(images),
            #[cfg(all(
                feature = "flock",
                target_arch = "x86_64",
                target_feature = "avx512f",
                target_feature = "avx512bw",
                target_feature = "avx512vbmi",
                target_feature = "gfni"
            ))]
            small: Box::new(std::array::from_fn(|nibble| {
                let mut table = [F128::ZERO; 16];
                for i in 1usize..16 {
                    let bit = i.trailing_zeros() as usize;
                    table[i] = table[i ^ (1 << bit)] + images[4 * nibble + bit];
                }
                table
            })),
        }
    }

    /// `out[j] += Phi(e_lo[j] * e_hi)`, 64 products at a time through the bit fold.
    pub(crate) fn fold_products(&self, e_lo: &[F128], e_hi: F128, out: &mut [F128]) {
        debug_assert_eq!(e_lo.len(), out.len());
        #[cfg(all(
            feature = "flock",
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "avx512bw",
            target_feature = "avx512vbmi",
            target_feature = "gfni"
        ))]
        if e_lo.len() <= 4 {
            let mut values = [F128::ZERO; 4];
            values[..e_lo.len()].copy_from_slice(e_lo);
            for (out, value) in out.iter_mut().zip(mul4(values, [e_hi; 4])) {
                let limbs = value.to_limbs();
                let mut mapped = F128::ZERO;
                for (limb, word) in limbs.into_iter().enumerate() {
                    for nibble in 0..16 {
                        mapped +=
                            self.small[16 * limb + nibble][(word >> (4 * nibble) & 15) as usize];
                    }
                }
                *out += mapped;
            }
            return;
        }
        #[cfg(not(feature = "flock"))]
        let mut rows = [[0u64; 2]; BLOCK];
        let mut folded = [F128::ZERO; BLOCK];
        for (e_lo, out) in e_lo.chunks(BLOCK).zip(out.chunks_mut(BLOCK)) {
            #[cfg(not(feature = "flock"))]
            let n = e_lo.len();
            #[cfg(feature = "flock")]
            self.fold.fold_scaled_fields(e_lo, e_hi, &mut folded);
            #[cfg(not(feature = "flock"))]
            {
                let (lo4, lo_r) = e_lo.as_chunks::<4>();
                for (k, e_lo) in lo4.iter().enumerate() {
                    for (j, p) in mul4(*e_lo, [e_hi; 4]).into_iter().enumerate() {
                        rows[4 * k + j] = p.to_limbs();
                    }
                }
                for (j, &e_lo) in lo_r.iter().enumerate() {
                    rows[4 * lo4.len() + j] = (e_lo * e_hi).to_limbs();
                }
                let rows = primitives::cast_slice::<[u64; 2], [u8; 16]>(&rows);
                self.fold.fold_block(&rows[..n], &mut folded);
            }
            let (out8, out_r) = out.as_chunks_mut::<8>();
            for (o, f) in out8.iter_mut().zip(folded.as_chunks::<8>().0) {
                xor_into8(o, f);
            }
            for (o, f) in out_r.iter_mut().zip(&folded[8 * out8.len()..]) {
                *o += *f;
            }
        }
    }
}
