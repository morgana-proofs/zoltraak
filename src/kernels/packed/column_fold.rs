// SPDX-License-Identifier: MIT OR Apache-2.0
//! Donor bit_fold::gfni256 column kernel, unchanged; unused row-lookup storage removed.
//! Source: leanVM43728bca, experimental_prover/primitives/src/bit_fold.rs.

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
))]
pub(super) use gfni::ColumnFold;
#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
)))]
pub(super) use primitives::bit_fold::BitFold as ColumnFold;

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
))]
mod gfni {
    //! The GFNI fold on 256-bit registers (AVX2 and GFNI, without the AVX-512 kernel's byte permutes), for
    //! a fold whose rows already come as byte columns:
    //!
    //! ```text
    //!     per 32 rows:  out byte o  +=  A[j][o] * (column j),  one affine instruction per column and output byte
    //!                   then a byte transpose of the 16 output-byte registers into 32 F128 values
    //! ```
    //!
    //! Sixteen registers hold eight accumulators at a time, so the columns are read twice.

    use core::arch::x86_64::*;

    use primitives::field::F128;
    const BLOCK: usize = 64;

    /// Bytes of an F128.
    const OUT_BYTES: usize = 16;

    /// The GFNI column matrices.
    #[derive(Clone, Debug)]
    pub(crate) struct ColumnFold {
        /// `matrices[j][o]` maps byte `j` of a row to byte `o` of its weights' sum.
        matrices: Vec<[u64; OUT_BYTES]>,
    }

    /// Byte `o` of a weight.
    fn byte(w: F128, o: usize) -> u8 {
        (w.to_limbs()[o / 8] >> (8 * (o % 8))) as u8
    }

    /// The four words of a register.
    #[inline]
    #[target_feature(enable = "avx2")]
    fn words(v: __m256i) -> [u64; 4] {
        let mut out = [0u64; 4];
        primitives::store_at(&mut out, 0, v);
        out
    }

    impl ColumnFold {
        pub(crate) fn new(weights: &[F128]) -> Self {
            assert!(!weights.is_empty() && weights.len().is_multiple_of(8));
            // The affine instruction reads result bit `k` off matrix byte `7 - k`: its bit `s` is bit `k` of byte `o`
            // of the weight of bit `s` of the input byte.
            let matrices = weights
                .as_chunks::<8>()
                .0
                .iter()
                .map(|w| {
                    std::array::from_fn(|o| {
                        (0..8).fold(0u64, |m, k| {
                            let row =
                                (0..8).fold(0u8, |row, s| row | (byte(w[s], o) >> k & 1) << s);
                            m | u64::from(row) << (8 * (7 - k))
                        })
                    })
                })
                .collect();
            Self { matrices }
        }

        #[inline]
        pub(crate) fn fold_columns<const CHUNKS: usize>(
            &self,
            cols: &[[u8; BLOCK]; CHUNKS],
            out: &mut [F128; BLOCK],
        ) {
            assert_eq!(self.matrices.len(), CHUNKS);
            // SAFETY: AVX2 and GFNI are enabled at compile time (the module's cfg).
            unsafe { self.fold_columns_avx2(cols, out) }
        }

        #[target_feature(enable = "avx2", enable = "gfni")]
        fn fold_columns_avx2<const CHUNKS: usize>(
            &self,
            cols: &[[u8; BLOCK]; CHUNKS],
            out: &mut [F128; BLOCK],
        ) {
            let mats: &[[u64; OUT_BYTES]; CHUNKS] =
                self.matrices.as_slice().try_into().expect("one per byte");
            for half in 0..2 {
                // Column `j`'s bytes of rows `32 half ..`.
                let col = |j: usize| -> __m256i { primitives::load_at(&cols[j], 32 * half) };
                let mut acc = [_mm256_setzero_si256(); OUT_BYTES];
                for o0 in (0..OUT_BYTES).step_by(8) {
                    let mut a8 = [_mm256_setzero_si256(); 8];
                    for (j, m) in mats.iter().enumerate() {
                        let x = col(j);
                        for (o, a) in a8.iter_mut().enumerate() {
                            let g = _mm256_gf2p8affine_epi64_epi8::<0>(
                                x,
                                _mm256_set1_epi64x(m[o0 + o] as i64),
                            );
                            *a = _mm256_xor_si256(*a, g);
                        }
                    }
                    acc[o0..o0 + 8].copy_from_slice(&a8);
                }
                // acc[o] byte 16 l + p is byte o of row 32 half + 16 l + p.
                primitives::bits::transpose_bytes16x16_per_lane256(&mut acc);
                for k in 0..16 {
                    let v = words(acc[k]);
                    for l in 0..2 {
                        out[32 * half + 16 * l + k] = F128::new(v[2 * l], v[2 * l + 1]);
                    }
                }
            }
        }
    }
}

/// Apply 64 field weights to 64 packed bit columns. The 64 outputs are the
/// weighted sums for the bit positions in the input words.
pub(crate) struct BitColumnWeights(ColumnFold);

impl BitColumnWeights {
    pub(crate) fn new(weights: &[primitives::field::F128]) -> Self {
        Self(ColumnFold::new(weights))
    }
    pub(crate) fn fold(&self, words: &[u64; 64]) -> [primitives::field::F128; 64] {
        self.fold_words::<8>(words)
    }

    /// Project one lane of interleaved words with the same donor transpose and
    /// column-fold kernels as a contiguous PCS projection.
    pub(crate) fn fold_interleaved<const BYTES: usize, const LANES: usize>(
        &self,
        words: &[u64],
        lane: usize,
    ) -> [primitives::field::F128; 64] {
        if LANES == 1 {
            return self.fold_words::<BYTES>(words);
        }
        let mut columns = [[0u8; 64]; BYTES];
        for (col, block) in columns.iter_mut().zip(words.chunks(8 * LANES)) {
            let (full, tail) = block.as_chunks::<LANES>();
            let mut v = [0u64; 8];
            for (dst, row) in v.iter_mut().zip(full) {
                *dst = row[lane].to_le();
            }
            if let Some(w) = tail.get(lane) {
                v[full.len()] = w.to_le();
            }
            primitives::bits::bit_transpose_64bytes(
                primitives::cast_slice(&v).try_into().unwrap(),
                col,
            );
        }
        let mut values = [primitives::field::F128::ZERO; 64];
        self.0.fold_columns(&columns, &mut values);
        values
    }
    /// The PCS block projection: transpose eight packed words per byte
    /// column, then fold all columns with the donor's prepared map.
    pub(crate) fn fold_words<const BYTES: usize>(
        &self,
        words: &[u64],
    ) -> [primitives::field::F128; 64] {
        debug_assert!(words.len() <= BYTES * 8);
        let mut columns = [[0u8; 64]; BYTES];
        let (groups, tail) = words.as_chunks::<8>();
        for (col, words) in columns.iter_mut().zip(groups) {
            #[cfg(target_endian = "big")]
            let words = &words.map(u64::to_le);
            let bytes: &[u8; 64] = primitives::cast_slice(words).try_into().unwrap();
            primitives::bits::bit_transpose_64bytes(bytes, col);
        }
        if !tail.is_empty() {
            let mut last = [0u64; 8];
            last[..tail.len()].copy_from_slice(tail);
            #[cfg(target_endian = "big")]
            let last = last.map(u64::to_le);
            primitives::bits::bit_transpose_64bytes(
                primitives::cast_slice(&last).try_into().unwrap(),
                &mut columns[groups.len()],
            );
        }
        let mut values = [primitives::field::F128::ZERO; 64];
        self.0.fold_columns(&columns, &mut values);
        values
    }
}
