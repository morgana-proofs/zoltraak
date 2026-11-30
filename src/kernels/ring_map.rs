// SPDX-License-Identifier: MIT OR Apache-2.0
//! Extracted from LeanVM 43728bca experimental pcs/ring_switch.rs.
//! The map and batched multiply/BitFold kernel are unchanged.

use primitives::bit_fold::{BLOCK, BitFold};
use primitives::field::{F128, mul4, xor_into8};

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
}
impl RingFold {
    pub(crate) fn new(images: &[F128; 128]) -> Self {
        Self {
            fold: BitFold::new(images),
        }
    }

    /// `out[j] += Phi(e_lo[j] * e_hi)`, 64 products at a time through the bit fold.
    pub(crate) fn fold_products(&self, e_lo: &[F128], e_hi: F128, out: &mut [F128]) {
        debug_assert_eq!(e_lo.len(), out.len());
        let mut rows = [[0u64; 2]; BLOCK];
        let mut folded = [F128::ZERO; BLOCK];
        for (e_lo, out) in e_lo.chunks(BLOCK).zip(out.chunks_mut(BLOCK)) {
            let n = e_lo.len();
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
