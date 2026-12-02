//! Byte-column folding with the same GFNI linear maps used by LeanVM.
//! Each tile contracts 64 instance bits into 64 field elements without
//! data-dependent table lookups. The field basis is untouched.
use core::arch::x86_64::*;
use flock_field::F128;
use rayon::prelude::*;

#[inline]
pub(crate) unsafe fn transpose(r: &mut [__m512i; 16]) {
    unsafe {
        const REV: [usize; 16] = [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15];
        *r = std::array::from_fn(|i| r[REV[i]]);
        macro_rules! stage {
            ($lo:ident,$hi:ident) => {{
                let mut t = [_mm512_setzero_si512(); 16];
                for i in 0..8 {
                    t[2 * i] = $lo(r[i], r[i + 8]);
                    t[2 * i + 1] = $hi(r[i], r[i + 8]);
                }
                *r = t;
            }};
        }
        stage!(_mm512_unpacklo_epi8, _mm512_unpackhi_epi8);
        stage!(_mm512_unpacklo_epi16, _mm512_unpackhi_epi16);
        stage!(_mm512_unpacklo_epi32, _mm512_unpackhi_epi32);
        stage!(_mm512_unpacklo_epi64, _mm512_unpackhi_epi64);
    }
}

pub(crate) fn fold(z: &[u8], m: usize, k_log: usize, useful: usize, eq: &[F128]) -> Vec<F128> {
    fold_live(z, m, k_log, useful, eq, eq.len())
}
pub(crate) fn fold_live(
    z: &[u8],
    m: usize,
    k_log: usize,
    useful: usize,
    eq: &[F128],
    live_rows: usize,
) -> Vec<F128> {
    let k = 1usize << k_log;
    assert!(k >= 64 && m - k_log >= 6 && useful <= k);
    assert_eq!(z.len(), (1usize << m) / 8);
    assert_eq!(eq.len(), 1usize << (m - k_log));
    assert!(live_rows <= eq.len());
    let tiles = live_rows.div_ceil(64);
    let z = &z[..tiles * 8 * k];
    let tiles_per_chunk = tiles.div_ceil(rayon::current_num_threads()).max(1);
    z.par_chunks(tiles_per_chunk * 8 * k)
        .enumerate()
        .map(|(chunk, bytes)| {
            let mut out = vec![F128::ZERO; k];
            for (t, tile) in bytes.chunks_exact(8 * k).enumerate() {
                let first = (chunk * tiles_per_chunk + t) * 64;
                let matrices: [[u64; 16]; 8] = std::array::from_fn(|j| {
                    std::array::from_fn(|o| {
                        (0..8).fold(0u64, |matrix, bit| {
                            let row = (0..8).fold(0u8, |row, s| {
                                let index = first + 8 * j + s;
                                let w = if index < live_rows {
                                    eq[index]
                                } else {
                                    F128::ZERO
                                };
                                let byte =
                                    ((if o < 8 { w.lo } else { w.hi }) >> (8 * (o % 8))) as u8;
                                row | ((byte >> bit) & 1) << s
                            });
                            matrix | u64::from(row) << (8 * (7 - bit))
                        })
                    })
                });
                for start in (0..useful).step_by(64) {
                    // Every load is within a stripe: k is a multiple of 64.
                    unsafe {
                        let mut acc = [_mm512_setzero_si512(); 16];
                        for j in 0..8 {
                            let x = _mm512_loadu_si512(tile.as_ptr().add(j * k + start).cast());
                            for o in 0..16 {
                                acc[o] = _mm512_xor_si512(
                                    acc[o],
                                    _mm512_gf2p8affine_epi64_epi8::<0>(
                                        x,
                                        _mm512_set1_epi64(matrices[j][o] as i64),
                                    ),
                                );
                            }
                        }
                        transpose(&mut acc);
                        for (p, r) in acc.into_iter().enumerate() {
                            let mut limbs = [0u64; 8];
                            _mm512_storeu_si512(limbs.as_mut_ptr().cast(), r);
                            for lane in 0..4 {
                                let index = start + 16 * lane + p;
                                if index < useful {
                                    out[index] += F128 {
                                        lo: limbs[2 * lane],
                                        hi: limbs[2 * lane + 1],
                                    };
                                }
                            }
                        }
                    }
                }
            }
            out
        })
        .reduce(
            || vec![F128::ZERO; k],
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    *x += y;
                }
                a
            },
        )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn gfni_fold_matches_scalar_with_arbitrary_weights_and_partial_columns() {
        let mut seed = 0x965f3201abccdd77u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for k_log in [6, 7, 10] {
            for n_log in [6, 7, 9] {
                let k = 1 << k_log;
                let n = 1 << n_log;
                let bytes: Vec<u8> = (0..k * n / 8).map(|_| next() as u8).collect();
                let weights: Vec<F128> = (0..n)
                    .map(|_| F128 {
                        lo: next(),
                        hi: next(),
                    })
                    .collect();
                let dense =
                    crate::lincheck::partial_fold_packed_z(&bytes, k_log + n_log, k_log, &weights);
                for useful in [0, 1, 63, 64, 65, k - 1, k] {
                    if useful > k {
                        continue;
                    }
                    let got = fold(&bytes, k_log + n_log, k_log, useful, &weights);
                    assert_eq!(&got[..useful], &dense[..useful]);
                    assert!(got[useful..].iter().all(|x| *x == F128::ZERO));
                }
            }
        }
    }
}

#[cfg(test)]
#[test]
fn live_row_gfni_fold_matches_dense_for_zero_tail_and_byte_boundaries() {
    let mut seed = 0x12eab97855aaff13u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for k_log in [6usize, 9] {
        let k = 1 << k_log;
        let n = 512;
        let weights = (0..n)
            .map(|_| F128::new(next(), next()))
            .collect::<Vec<_>>();
        for rows in [0usize, 1, 3, 63, 64, 65, 127, 128, 129, 511, 512] {
            let mut packed = (0..k * n / 8).map(|_| next() as u8).collect::<Vec<_>>();
            let dirty_tail = packed.clone();
            for (group, stripe) in packed.chunks_exact_mut(k).enumerate() {
                let live = rows.saturating_sub(group * 8).min(8);
                let mask = ((1u16 << live) - 1) as u8;
                for byte in stripe {
                    *byte &= mask;
                }
            }
            let expected =
                crate::lincheck::partial_fold_packed_z(&packed, k_log + 9, k_log, &weights);
            assert_eq!(
                fold_live(&packed, k_log + 9, k_log, k, &weights, rows),
                expected
            );
            assert_eq!(
                fold_live(&dirty_tail, k_log + 9, k_log, k, &weights, rows),
                expected
            );
            assert_eq!(
                crate::lincheck::partial_fold_packed_z_rows_best(
                    &packed,
                    k_log + 9,
                    k_log,
                    k,
                    &weights,
                    rows
                ),
                expected
            );
        }
    }
}
