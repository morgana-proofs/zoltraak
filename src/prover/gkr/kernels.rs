// SPDX-License-Identifier: MIT OR Apache-2.0
// Copied from LeanVM experimental keccak_gkr/kernels.rs; independent A, B, C views of the donor quadratic relation.
//! The bit-level kernels of the layer prover, over one block position at a time: the 32 packs of
//! one bit position of one block.
//!
//! Each has a portable form and, where it pays, an AVX-512 one (AVX-512BW, VPCLMULQDQ, GFNI), an
//! AVX2 one (PCLMULQDQ, and VPCLMULQDQ where it is) and a NEON one (PMULL), which agree bit for bit.
//! The vector forms are compiled only where their features are. With AVX2 and GFNI a block's
//! [`skip_row`]s are summed on residues instead (`skip_gfni`), and with AVX2 and PCLMULQDQ but no GFNI on a
//! row's shared cofactors (`skip_clmul`). On x86 with AVX2 the table rows come from byte maps
//! (`table_maps`), so [`fold_groups`] keeps only its portable and NEON forms.

use primitives::field::gf2_64::mul_wide;

use super::BLOCK_WORDS;
use crate::prover::gkr::basis::carry;
use crate::prover::gkr::rmfe::RMFE;

cfg_select! {
    all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "avx512bw",
        target_feature = "vpclmulqdq",
        target_feature = "gfni"
    ) => {
        use x86 as simd;
    }
    all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "pclmulqdq"
    ) => {
        use avx2 as simd;
    }
    all(target_arch = "aarch64", target_feature = "aes") => {
        use neon as simd;
    }
    _ => {
        mod simd {
            pub use super::{
                embed_extend_portable as embed_extend, embed_portable as embed, fold_groups_portable as fold_groups,
                products_portable as products, skip_row_portable as skip_row,
            };
        }
    }
}

/// Packs in a block position.
pub(crate) const PACKS: usize = 32;
/// Packs the bit-level rounds fold together: half a block.
pub const GROUP: usize = 16;
/// Variables indexing the packs of a group.
pub(crate) const SKIP: usize = 4;
/// Points of `{0, 1, infinity}^SKIP`, and those of them with a coordinate at infinity.
pub(crate) const TERNARY: usize = 3usize.pow(SKIP as u32);
pub(crate) const MIXED: usize = TERNARY - GROUP;
/// The mixed points of a block position's two groups, rounded up to whole vectors.
pub const SLOTS: usize = (2 * MIXED).next_multiple_of(8);

/// Sums of `value * weight word`, a 128-bit product each, laid out as the vector kernel leaves
/// them: entry `i` of a run of eight sits at `lane(i)`.
#[derive(Clone, Copy)]
#[repr(C, align(64))]
pub struct Lanes(pub(crate) [u128; 4]);

/// The [`Lanes`] of entry `i`, and its lane there.
#[inline(always)]
const fn lane(i: usize) -> (usize, usize) {
    (2 * (i / 8) + i % 2, (i % 8) / 2)
}

/// Per mixed point of each group, the sum over positions of `weight * product`, as two
/// partial products.
pub struct SkipAcc(pub(crate) [[Lanes; SLOTS / 4]; 2]);

impl SkipAcc {
    pub fn new() -> Box<Self> {
        Box::new(Self([[Lanes([0; 4]); SLOTS / 4]; 2]))
    }

    pub fn clear(&mut self) {
        self.0 = [[Lanes([0; 4]); SLOTS / 4]; 2];
    }

    /// The sum at slot `i`, of its two partial products.
    pub fn get(&self, i: usize) -> [u64; 3] {
        let (v, l) = lane(i);
        let partial: [u128; 2] = std::array::from_fn(|k| self.0[k][v].0[l]);
        carry(&partial)
    }
}

/// The points of `{0, 1, infinity}^2` of the high two variables, with infinity as 2, in the
/// order [`extend_group`] builds their values: the four binary points, then the mixed ones.
const HIGH: [(usize, usize); 9] = [
    (0, 0),
    (1, 0),
    (0, 1),
    (1, 1),
    (2, 0),
    (2, 1),
    (0, 2),
    (1, 2),
    (2, 2),
];
/// The mixed points of the low two variables, in the order their values fill a vector.
const LOW_MIXED: [(usize, usize); 4] = [(2, 0), (2, 1), (0, 2), (1, 2)];

/// The slot of output `i` of group `half` of a block position: each group's first 64 outputs
/// are whole vectors, and their last outputs share a pair of slots.
#[inline(always)]
pub const fn slot(half: usize, i: usize) -> usize {
    if i < 64 { 64 * half + i } else { 128 + half }
}

/// Extend one group's values on the binary cube to the mixed points of `{0, 1, infinity}^SKIP`:
/// along each variable, the value at infinity is the sum of the two others.
///
/// The values are four vectors of four, the high two variables across the vectors and the low
/// two within them. Across, there are nine vectors, five of them new. Within each of the nine,
/// the low variables have five mixed points: four filling a vector, and the sum of all four
/// lanes. The outputs are the new vectors' binary points, every vector's four low mixed points,
/// then every vector's lane sum; [`mixed_points`] names each by its ternary digits.
pub(crate) fn extend_group(v: &[u32; GROUP]) -> [u32; MIXED] {
    let q = |k: usize| -> [u32; 4] { v[4 * k..][..4].try_into().unwrap() };
    let x = |a: [u32; 4], b: [u32; 4]| -> [u32; 4] { std::array::from_fn(|l| a[l] ^ b[l]) };
    let (w4, w5) = (x(q(0), q(1)), x(q(2), q(3)));
    let w = [
        q(0),
        q(1),
        q(2),
        q(3),
        w4,
        w5,
        x(q(0), q(2)),
        x(q(1), q(3)),
        x(w4, w5),
    ];
    let mut out = [0u32; MIXED];
    for (k, w) in w[4..].iter().enumerate() {
        out[4 * k..][..4].copy_from_slice(w);
    }
    for (k, w) in w.iter().enumerate() {
        out[20 + 4 * k..][..4].copy_from_slice(&[
            w[0] ^ w[1],
            w[2] ^ w[3],
            w[0] ^ w[2],
            w[1] ^ w[3],
        ]);
        out[56 + k] = w[0] ^ w[1] ^ w[2] ^ w[3];
    }
    out
}

/// The ternary index of each output of [`extend_group`]: variable `k`'s point is its `k`-th
/// digit, with infinity as 2.
pub(crate) fn mixed_points() -> [usize; MIXED] {
    let index = |(c0, c1): (usize, usize), (c2, c3): (usize, usize)| c0 + 3 * c1 + 9 * c2 + 27 * c3;
    std::array::from_fn(|i| match i {
        0..20 => index(((i % 4) & 1, (i % 4) >> 1), HIGH[4 + i / 4]),
        20..56 => index(LOW_MIXED[(i - 20) % 4], HIGH[(i - 20) / 4]),
        _ => index((2, 2), HIGH[i - 56]),
    })
}

/// Both groups of a block position, at their [`slot`]s.
pub fn extend(packs: &[u32; PACKS], out: &mut [u32; SLOTS]) {
    for half in 0..2 {
        let e = extend_group(packs[GROUP * half..][..GROUP].try_into().unwrap());
        for (i, &e) in e.iter().enumerate() {
            out[slot(half, i)] = e;
        }
    }
}

/// [`extend`] of [`embed`].
#[inline(always)]
pub fn embed_extend(words: &[u64; BLOCK_WORDS], out: &mut [u32; SLOTS]) {
    simd::embed_extend(words, out)
}

pub fn embed_extend_portable(words: &[u64; BLOCK_WORDS], out: &mut [u32; SLOTS]) {
    extend(&embed(words), out)
}

/// The 32 packs of a block position, embedded.
#[inline(always)]
pub fn embed(words: &[u64; BLOCK_WORDS]) -> [u32; PACKS] {
    simd::embed(words)
}

pub fn embed_portable(words: &[u64; BLOCK_WORDS]) -> [u32; PACKS] {
    std::array::from_fn(|q| RMFE.embed((words[q / 4] >> (16 * (q % 4))) as u16))
}

/// The unprojected A*B + embed(ones)*C of 32 packs.
#[inline(always)]
pub fn products(a: &[u32; PACKS], b: &[u32; PACKS], c: &[u32; PACKS]) -> [u64; PACKS] {
    simd::products(a, b, c)
}

pub fn products_portable(a: &[u32; PACKS], b: &[u32; PACKS], c: &[u32; PACKS]) -> [u64; PACKS] {
    std::array::from_fn(|q| {
        (mul_wide(a[q] as u64, b[q] as u64) ^ mul_wide(RMFE.ones as u64, c[q] as u64)) as u64
    })
}

/// For every pattern, `acc[p] += weights * e[0][p] * e[1][p]`.
#[inline(always)]
pub fn skip_row(acc: &mut SkipAcc, e: &[[u32; SLOTS]; 2], weights: &[u64; 2]) {
    simd::skip_row(acc, e, weights)
}

#[allow(clippy::needless_range_loop)] // Same slice indexing as the donor kernel.
pub fn skip_row_portable(acc: &mut SkipAcc, e: &[[u32; SLOTS]; 2], weights: &[u64; 2]) {
    for p in 0..SLOTS {
        let product = mul_wide(e[0][p] as u64, e[1][p] as u64) as u64;
        let (v, l) = lane(p);
        for (k, &weight) in weights.iter().enumerate() {
            acc.0[k][v].0[l] ^= mul_wide(product, weight);
        }
    }
}

/// For both groups of a block position, `sum over the group's packs of weights[.][q] * e[q]`,
/// as two partial products.
#[inline(always)]
pub fn fold_groups(e: &[u32; PACKS], weights: &[[u64; GROUP]; 2]) -> [[u128; 2]; 2] {
    simd::fold_groups(e, weights)
}

pub fn fold_groups_portable(e: &[u32; PACKS], weights: &[[u64; GROUP]; 2]) -> [[u128; 2]; 2] {
    std::array::from_fn(|half| {
        std::array::from_fn(|k| {
            (0..GROUP).fold(0, |acc, q| {
                acc ^ mul_wide(e[GROUP * half + q] as u64, weights[k][q])
            })
        })
    })
}

/// Byte `k` of the embedding of each nibble of a pack: table `4 * k + n` is nibble `n`, low
/// first. The vector forms without an affine byte map look an embedding up a nibble at a time.
pub static NIBBLES: [[u8; 16]; 12] = {
    let mut tables = [[0u8; 16]; 12];
    let mut i = 0;
    while i < 12 {
        let (k, n) = (i / 4, i % 4);
        let mut v = 0;
        while v < 16 {
            let mut e = 0;
            let mut t = 0;
            while t < 4 {
                if v >> t & 1 == 1 {
                    e ^= RMFE.emb[4 * n + t];
                }
                t += 1;
            }
            tables[i][v] = (e >> (8 * k)) as u8;
            v += 1;
        }
        i += 1;
    }
    tables
};

cfg_select! {
    all(target_arch="x86_64",target_feature="avx2",target_feature="gfni") => { pub use crate::prover::gkr::skip_gfni::SkipKernel; }
    all(target_arch="x86_64",target_feature="avx2",target_feature="pclmulqdq") => { pub use crate::prover::gkr::skip_clmul::SkipKernel; }
    _ => {
        /// The donor's reusable per-block accumulator and embedding scratch.
        pub struct SkipBlock<'a> {
            acc: Box<SkipAcc>,
            extended: [[u32; SLOTS]; 2],
            weights: &'a [[u64; 2]],
        }
        pub struct SkipKernel<'a> { weights: &'a [[u64; 2]] }
        impl<'a> SkipKernel<'a> {
            pub fn new(weights: &'a [[u64; 2]], _layout: &super::operands::OperandLayout, _needs_mask: bool) -> Self { Self { weights } }
            pub fn scratch(&self) -> Box<SkipBlock<'a>> {
                Box::new(SkipBlock { acc: SkipAcc::new(), extended: [[0; SLOTS]; 2], weights: self.weights })
            }
        }
        impl SkipBlock<'_> {
            pub fn run(&mut self, pool: &[u64], layout: &super::operands::OperandLayout) {
                self.acc.clear();
                for (j, weight) in self.weights.iter().enumerate() {
                    for (side, e) in self.extended.iter_mut().enumerate() {
                        embed_extend(&layout.operand(pool, side, j), e);
                    }
                    skip_row(&mut self.acc, &self.extended, weight);
                }
            }
            pub fn get(&self, i: usize) -> [u64; 3] { self.acc.get(i) }
        }
    }
}

/// [`products`] on a register of [`Vector`](crate::prover::gkr::clmul::Vector) lanes, two packs to a lane: the
/// x86 form at every width.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
))]
#[inline(always)]
pub fn products_clmul(a: &[u32; PACKS], b: &[u32; PACKS], c: &[u32; PACKS]) -> [u64; PACKS] {
    use crate::prover::gkr::clmul::{V, Vector};
    let ones = V::splat(RMFE.ones as u64);
    let mut out = [0u64; PACKS];
    for q in (0..PACKS).step_by(2 * V::N) {
        // SAFETY: q indexes a full vector of packs and the same number of output words.
        unsafe {
            let (a, b, c) = (
                V::load_packs(a.as_ptr().add(q)),
                V::load_packs(b.as_ptr().add(q)),
                V::load_packs(c.as_ptr().add(q)),
            );
            let (even, odd) = (
                a.clmul::<0x00>(b).xor(c.clmul::<0x00>(ones)),
                a.clmul::<0x11>(b).xor(c.clmul::<0x11>(ones)),
            );
            V::store(out.as_mut_ptr().add(q), even.unpacklo(odd));
        }
    }
    out
}

/// Compiled only where its features are, so its kernels are safe to call.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "vpclmulqdq",
    target_feature = "gfni"
))]
mod x86 {
    use core::arch::x86_64::*;

    use super::*;
    pub use super::{
        embed_extend_portable as embed_extend, fold_groups_portable as fold_groups,
        products_clmul as products, skip_row_portable as skip_row,
    };

    /// The matrices sending a pack's low and high byte to each byte of its embedding. An affine
    /// byte map reads output bit `t` off matrix byte `7 - t`.
    const MATRICES: [[i64; 3]; 2] = {
        let mut m = [[0i64; 3]; 2];
        let mut half = 0;
        while half < 2 {
            let mut k = 0;
            while k < 3 {
                let mut matrix = 0u64;
                let mut t = 0;
                while t < 8 {
                    let mut row = 0u64;
                    let mut i = 0;
                    while i < 8 {
                        row |= ((RMFE.emb[8 * half + i] >> (8 * k + t) & 1) as u64) << i;
                        i += 1;
                    }
                    matrix |= row << (8 * (7 - t));
                    t += 1;
                }
                m[half][k] = matrix as i64;
                k += 1;
            }
            half += 1;
        }
        m
    };

    #[inline(always)]
    pub fn embed(words: &[u64; BLOCK_WORDS]) -> [u32; PACKS] {
        unsafe {
            let v = _mm512_loadu_si512(words.as_ptr().cast());
            let low = _mm512_or_si512(
                embedding_byte(v, 0),
                _mm512_slli_epi16(embedding_byte(v, 1), 8),
            );
            let high = embedding_byte(v, 2);
            // Interleaving the halves leaves each lane's four low packs, then its four high ones.
            let (first, second) = (
                _mm512_unpacklo_epi16(low, high),
                _mm512_unpackhi_epi16(low, high),
            );
            let mut out = [0u32; PACKS];
            let order = |from: i64| {
                _mm512_setr_epi64(
                    from,
                    from + 1,
                    8 + from,
                    9 + from,
                    from + 2,
                    from + 3,
                    10 + from,
                    11 + from,
                )
            };
            _mm512_storeu_si512(
                out.as_mut_ptr().cast(),
                _mm512_permutex2var_epi64(first, order(0), second),
            );
            _mm512_storeu_si512(
                out.as_mut_ptr().add(16).cast(),
                _mm512_permutex2var_epi64(first, order(4), second),
            );
            out
        }
    }

    /// Byte `k` of the embedding of each pack of `v`, in the low byte of the pack's 16 bits.
    #[inline(always)]
    unsafe fn embedding_byte(v: __m512i, k: usize) -> __m512i {
        unsafe {
            let lo = _mm512_gf2p8affine_epi64_epi8(v, _mm512_set1_epi64(MATRICES[0][k]), 0);
            let hi = _mm512_gf2p8affine_epi64_epi8(v, _mm512_set1_epi64(MATRICES[1][k]), 0);
            _mm512_and_si512(
                _mm512_xor_si512(lo, _mm512_srli_epi16(hi, 8)),
                _mm512_set1_epi16(0x00ff),
            )
        }
    }
}

/// Compiled only where its features are, so its kernels are safe to call. The embedding is
/// NEON's nibble lookups, and the products are on a register of [`Vector`](crate::prover::gkr::clmul::Vector)
/// lanes, two packs to a lane.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq",
    not(all(
        target_feature = "avx512f",
        target_feature = "avx512bw",
        target_feature = "vpclmulqdq",
        target_feature = "gfni"
    ))
))]
mod avx2 {
    use core::arch::x86_64::*;

    use super::*;
    pub use super::{
        embed_extend_portable as embed_extend, fold_groups_portable as fold_groups,
        products_clmul as products, skip_row_portable as skip_row,
    };

    /// The 32 packs of a block position, embedded, four to a register.
    #[inline(always)]
    fn embed_vectors(words: &[u64; BLOCK_WORDS]) -> [__m128i; 8] {
        // SAFETY: the loads are of the tables and the eight words.
        unsafe {
            let t: [__m256i; 12] = std::array::from_fn(|i| {
                _mm256_broadcastsi128_si256(_mm_loadu_si128(NIBBLES[i].as_ptr().cast()))
            });
            let mask = _mm256_set1_epi8(0x0f);
            let (low_byte, high_byte) = (
                _mm256_set1_epi16(0x00ff),
                _mm256_set1_epi16(0xff00u16 as i16),
            );
            let mut out = [_mm_setzero_si128(); 8];
            for half in 0..2 {
                let v = _mm256_loadu_si256(words.as_ptr().add(4 * half).cast());
                // A pack's low byte holds its nibbles 0 and 1, its high byte nibbles 2 and 3.
                let nibbles = [
                    _mm256_and_si256(v, mask),
                    _mm256_and_si256(_mm256_srli_epi16(v, 4), mask),
                ];
                // Byte `k` of the embedding of each byte, read as a pack's low byte or as its high one.
                let look = |k: usize, high: usize| {
                    _mm256_xor_si256(
                        _mm256_shuffle_epi8(t[4 * k + 2 * high], nibbles[0]),
                        _mm256_shuffle_epi8(t[4 * k + 2 * high + 1], nibbles[1]),
                    )
                };
                let low = _mm256_or_si256(
                    _mm256_and_si256(
                        _mm256_xor_si256(look(0, 0), _mm256_srli_epi16(look(0, 1), 8)),
                        low_byte,
                    ),
                    _mm256_and_si256(
                        _mm256_xor_si256(_mm256_slli_epi16(look(1, 0), 8), look(1, 1)),
                        high_byte,
                    ),
                );
                let high = _mm256_and_si256(
                    _mm256_xor_si256(look(2, 0), _mm256_srli_epi16(look(2, 1), 8)),
                    low_byte,
                );
                // Per lane, its four low packs, then its four high ones.
                let (first, second) = (
                    _mm256_unpacklo_epi16(low, high),
                    _mm256_unpackhi_epi16(low, high),
                );
                out[4 * half] = _mm256_castsi256_si128(first);
                out[4 * half + 1] = _mm256_castsi256_si128(second);
                out[4 * half + 2] = _mm256_extracti128_si256::<1>(first);
                out[4 * half + 3] = _mm256_extracti128_si256::<1>(second);
            }
            out
        }
    }

    #[inline(always)]
    pub fn embed(words: &[u64; BLOCK_WORDS]) -> [u32; PACKS] {
        let mut out = [0u32; PACKS];
        for (i, v) in embed_vectors(words).into_iter().enumerate() {
            // SAFETY: four packs at `4 * i`.
            unsafe { _mm_storeu_si128(out.as_mut_ptr().add(4 * i).cast(), v) };
        }
        out
    }
}

/// Compiled only where its feature is, so its kernels are safe to call.
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
mod neon {
    use core::arch::aarch64::*;
    use core::mem::transmute;

    use primitives::field::gf2_64::aarch64::{
        pmull, pmull_hi as mul_hi_scheduled, pmull_hi_asm as mul_hi, pmull_lo_asm as mul_lo,
    };

    use super::*;

    /// A linear map is the sum of its nibbles' images, so each byte of sixteen embeddings is four
    /// table lookups.
    #[inline(always)]
    pub fn embed(words: &[u64; BLOCK_WORDS]) -> [u32; PACKS] {
        unsafe {
            let t: [uint8x16_t; 12] = std::array::from_fn(|i| vld1q_u8(NIBBLES[i].as_ptr()));
            let mask = vdupq_n_u8(0x0f);
            let mut out = [0u32; PACKS];
            for half in 0..2 {
                // Pack `q` is bytes `2q` and `2q + 1`: the low bytes and the high bytes of sixteen.
                let bytes = vld2q_u8(words.as_ptr().cast::<u8>().add(32 * half));
                let nibbles = [
                    vandq_u8(bytes.0, mask),
                    vshrq_n_u8(bytes.0, 4),
                    vandq_u8(bytes.1, mask),
                    vshrq_n_u8(bytes.1, 4),
                ];
                let byte = |k: usize| {
                    let look = |n: usize| vqtbl1q_u8(t[4 * k + n], nibbles[n]);
                    veorq_u8(veorq_u8(look(0), look(1)), veorq_u8(look(2), look(3)))
                };
                let (b0, b1, b2) = (byte(0), byte(1), byte(2));
                let zero = vdupq_n_u8(0);
                let (lo, hi) = (vzip1q_u8(b0, b1), vzip2q_u8(b0, b1));
                let (top_lo, top_hi) = (vzip1q_u8(b2, zero), vzip2q_u8(b2, zero));
                let dst = out.as_mut_ptr().add(16 * half);
                for (i, (l, h)) in [(lo, top_lo), (hi, top_hi)].into_iter().enumerate() {
                    let (l, h) = (vreinterpretq_u16_u8(l), vreinterpretq_u16_u8(h));
                    vst1q_u32(dst.add(8 * i), vreinterpretq_u32_u16(vzip1q_u16(l, h)));
                    vst1q_u32(dst.add(8 * i + 4), vreinterpretq_u32_u16(vzip2q_u16(l, h)));
                }
            }
            out
        }
    }

    /// Two packs, a lane each.
    #[inline(always)]
    unsafe fn load(p: *const u32) -> uint64x2_t {
        unsafe { vmovl_u32(vld1_u32(p)) }
    }

    /// [`extend_group`] on the four vectors of a group, the values staying in registers: a
    /// vector's low mixed points are two table lookups, and its lane sum is returned for the last
    /// one, which [`embed_extend`] stores with the other group's.
    #[inline(always)]
    unsafe fn extend_vectors(v: [uint32x4_t; 4], out: *mut u32) -> uint32x4_t {
        const FIRST: [u8; 16] = [0, 1, 2, 3, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7];
        const SECOND: [u8; 16] = [4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15];
        unsafe {
            let (first, second) = (vld1q_u8(FIRST.as_ptr()), vld1q_u8(SECOND.as_ptr()));
            let (w4, w5) = (veorq_u32(v[0], v[1]), veorq_u32(v[2], v[3]));
            let w = [
                v[0],
                v[1],
                v[2],
                v[3],
                w4,
                w5,
                veorq_u32(v[0], v[2]),
                veorq_u32(v[1], v[3]),
                veorq_u32(w4, w5),
            ];
            for (k, &w) in w[4..].iter().enumerate() {
                vst1q_u32(out.add(4 * k), w);
            }
            let low: [uint32x4_t; 9] = std::array::from_fn(|k| {
                let b = vreinterpretq_u8_u32(w[k]);
                vreinterpretq_u32_u8(veorq_u8(vqtbl1q_u8(b, first), vqtbl1q_u8(b, second)))
            });
            for (k, &l) in low.iter().enumerate() {
                vst1q_u32(out.add(20 + 4 * k), l);
            }
            // Lanes 0 and 1 of a vector's low mixed points add to its lane sum: two vectors at a time.
            let pair = |a: uint32x4_t, b: uint32x4_t| {
                let z = vzip1q_u32(a, b);
                veorq_u32(z, vextq_u32::<2>(z, z))
            };
            for k in (0..8).step_by(4) {
                let (p, q) = (pair(low[k], low[k + 1]), pair(low[k + 2], low[k + 3]));
                vst1q_u32(
                    out.add(56 + k),
                    vreinterpretq_u32_u64(vzip1q_u64(
                        vreinterpretq_u64_u32(p),
                        vreinterpretq_u64_u32(q),
                    )),
                );
            }
            low[8]
        }
    }

    #[inline(always)]
    pub fn embed_extend(words: &[u64; BLOCK_WORDS], out: &mut [u32; SLOTS]) {
        unsafe {
            let e = embed(words);
            let v = |half: usize| -> [uint32x4_t; 4] {
                std::array::from_fn(|k| vld1q_u32(e.as_ptr().add(16 * half + 4 * k)))
            };
            let last0 = extend_vectors(v(0), out.as_mut_ptr());
            let last1 = extend_vectors(v(1), out.as_mut_ptr().add(64));
            let z = vzip1q_u32(last0, last1);
            vst1_u32(
                out.as_mut_ptr().add(128),
                vget_low_u32(veorq_u32(z, vextq_u32::<2>(z, z))),
            );
        }
    }

    /// The low lanes' product through the intrinsics, as [`mul_hi_scheduled`] is, for [`skip_row`]:
    /// its products are the bound there, and the compiler schedules them better around the rest of
    /// the loop than written-out ones.
    #[inline(always)]
    unsafe fn mul_lo_scheduled(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        unsafe { pmull(vgetq_lane_u64(a, 0), vgetq_lane_u64(b, 0)) }
    }

    #[inline(always)]
    pub fn products(a: &[u32; PACKS], b: &[u32; PACKS], c: &[u32; PACKS]) -> [u64; PACKS] {
        unsafe {
            let mut out = [0u64; PACKS];
            let ones = vdupq_n_u64(RMFE.ones as u64);
            for q in (0..PACKS).step_by(2) {
                let (a, b, c) = (
                    load(a.as_ptr().add(q)),
                    load(b.as_ptr().add(q)),
                    load(c.as_ptr().add(q)),
                );
                let (even, odd) = (
                    veorq_u64(mul_lo(a, b), mul_lo(c, ones)),
                    veorq_u64(mul_hi(a, b), mul_hi(c, ones)),
                );
                vst1q_u64(out.as_mut_ptr().add(q), vzip1q_u64(even, odd));
            }
            out
        }
    }

    /// Two slots at a time, their sums over the row kept in registers. The padding slots are
    /// skipped: [`extend`] never writes them, and nothing reads their sums.
    #[inline(always)]
    pub fn skip_row(acc: &mut SkipAcc, e: &[[u32; SLOTS]; 2], weights: &[u64; 2]) {
        unsafe {
            let w = weights.map(|w| vdupq_n_u64(w));
            for p in (0..2 * MIXED).step_by(2) {
                let (a, b) = (load(e[0].as_ptr().add(p)), load(e[1].as_ptr().add(p)));
                let pair = vzip1q_u64(mul_lo_scheduled(a, b), mul_hi_scheduled(a, b));
                let sums = w.map(|w| [mul_lo_scheduled(pair, w), mul_hi_scheduled(pair, w)]);
                for (k, sums) in sums.iter().enumerate() {
                    for (h, &sum) in sums.iter().enumerate() {
                        let (v, l) = lane(p + h);
                        let slot = (&mut acc.0[k][v].0[l] as *mut u128).cast::<u64>();
                        vst1q_u64(slot, veorq_u64(vld1q_u64(slot), sum));
                    }
                }
            }
        }
    }

    #[inline(always)]
    pub fn fold_groups(e: &[u32; PACKS], weights: &[[u64; GROUP]; 2]) -> [[u128; 2]; 2] {
        unsafe {
            std::array::from_fn(|half| {
                std::array::from_fn(|k| {
                    let mut acc = vdupq_n_u64(0);
                    for q in (0..GROUP).step_by(2) {
                        let (ze, zw) = (
                            load(e.as_ptr().add(GROUP * half + q)),
                            vld1q_u64(weights[k].as_ptr().add(q)),
                        );
                        acc = veorq_u64(acc, veorq_u64(mul_lo(ze, zw), mul_hi(ze, zw)));
                    }
                    transmute::<uint64x2_t, u128>(acc)
                })
            })
        }
    }
}
