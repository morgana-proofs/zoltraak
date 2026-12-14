// SPDX-License-Identifier: MIT OR Apache-2.0
//! RS64 evaluation in the AES byte basis. Adapted from Flock's fused
//! inverse-table / GFNI shift-reduction strategy (succinctlabs/flock,
//! d5050a6), using two AVX2 vectors and our own coset and pack weights.

use super::*;
use core::arch::x86_64::*;

pub(super) fn available() -> bool {
    is_x86_feature_detected!("avx2") && is_x86_feature_detected!("gfni")
}

type Column = [__m256i; 2];

/// Translating S and L by 8*k preserves the Lagrange basis. Thus input
/// byte k uses byte zero's table with the eight 64-bit lanes XORed by k.
/// The whole extension table fits in 16 KiB.
#[inline]
#[target_feature(enable = "avx2")]
fn extend(table: &[[u8; MESSAGE]], word: u64) -> Column {
    let mut sums = [_mm256_setzero_si256(); 2];
    for (k, byte) in word.to_le_bytes().into_iter().enumerate() {
        // SAFETY: both representations contain exactly 64 arbitrary bytes.
        // The by-value conversion does not require an aligned table.
        let pair = unsafe { std::mem::transmute::<[u8; MESSAGE], Column>(table[byte as usize]) };
        for h in 0..2 {
            let v = pair[h ^ (k >> 2)];
            let permuted = match k & 3 {
                0 => v,
                1 => _mm256_permute4x64_epi64::<0xb1>(v),
                2 => _mm256_permute4x64_epi64::<0x4e>(v),
                _ => _mm256_permute4x64_epi64::<0x1b>(v),
            };
            sums[h] = _mm256_xor_si256(sums[h], permuted);
        }
    }
    sums
}

/// Eight consecutive packs share the same high basis element. Multiply
/// their residuals by 1,u,...,u^7 before lifting the resulting bytes to E.
#[target_feature(enable = "avx2,gfni")]
fn accumulate(t: &Tables, row: &Operands, rest: &[F128], scale: F128, out: &mut [F128]) {
    let packs = row.packs();
    for (block, &weight) in rest.iter().take(packs.div_ceil(128)).enumerate() {
        let first = 128 * block;
        let live = 128.min(packs - first);
        let mut sum = [F128::ZERO; MESSAGE];
        for j in 0..live.div_ceil(8) {
            let mut acc = [_mm256_setzero_si256(); 2];
            for i in 0..8.min(live - 8 * j) {
                let pack = first + 8 * j + i;
                let [a, b, c] = [0, 1, 2].map(|op| extend(&t.extend, row.word(op, pack)));
                let u = _mm256_set1_epi8((1u8 << i) as i8);
                for h in 0..2 {
                    let v = _mm256_xor_si256(_mm256_gf2p8mul_epi8(a[h], b[h]), c[h]);
                    let scaled = if i == 0 {
                        v
                    } else {
                        _mm256_gf2p8mul_epi8(v, u)
                    };
                    acc[h] = _mm256_xor_si256(acc[h], scaled);
                }
            }
            // SAFETY: a Column consists of two 32-byte vectors.
            let bytes = unsafe { std::mem::transmute::<Column, [u8; MESSAGE]>(acc) };
            let lift = &t.convert[j * 256..(j + 1) * 256];
            for (s, v) in sum.iter_mut().zip(bytes) {
                *s += lift[v as usize];
            }
        }
        let factor = weight * scale;
        for (dst, v) in out.iter_mut().zip(sum) {
            *dst += factor * v;
        }
    }
}

/// # Safety
/// The host must support AVX2 and GFNI on all prover workers.
pub(super) unsafe fn message(
    rows: &[Operands],
    rest: &[F128],
    scale: impl Fn(&Operands) -> F128 + Sync,
) -> Vec<F128> {
    let t = tables();
    parallel::map_reduce_with_state(
        rows.len(),
        || (),
        || vec![F128::ZERO; MESSAGE],
        |(), out, i| {
            let row = &rows[i];
            let w = scale(row);
            if w != F128::ZERO {
                // SAFETY: guaranteed by the caller's CPU feature check.
                unsafe { accumulate(t, row, rest, w, out) };
            }
        },
        |mut a, b| {
            for (v, w) in a.iter_mut().zip(b) {
                *v += w;
            }
            a
        },
    )
}
