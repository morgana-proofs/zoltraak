// SPDX-License-Identifier: MIT OR Apache-2.0
// Copied from LeanVM experimental keccak_gkr/products_gfni.rs; independent A,B,C operands and runtime positions.
//! The product polynomial's bit sums by GFNI outer products (x86-64 with AVX2 and GFNI): once
//! [`coefficients`] has turned them back, the same values as the layer's digit buckets,
//! `sum over positions j of weights[j] (x) product(q, j)` for every pack `q` of a block and every
//! coefficient of its product.
//!
//! A product of two embeddings has degree below `8 * POINTS`, so it is fixed by its values at
//! [`POINTS`] points of GF(2^8), the field of GF2P8MULB, with distinct minimal polynomials. A value
//! is a byte: the embeddings' values are affine byte maps of the witness's bytes ([`EVAL`]), and
//! a product's are byte products. The sums are taken over the values' bits, which the inverse of
//! the evaluation map ([`CRT`]) sends back to coefficients once a layer ([`coefficients`]).
//!
//! Eight consecutive wire positions are a *lane byte*. For its positions `j_0 .. j_7`
//! and one byte `b` of their weights, GF2P8AFFINEQB with the matrix `M_b` maps a *column byte*
//! (bit `k` = one bit of a value of `product(q, j_k)`) to byte `b` of the sum of the weights of
//! the positions whose bit is set: the lane byte's share of that bit's sum. One instruction does
//! this for 32 (pack, bit) column bytes at once.
//!
//! Per block, two phases:
//! 1. per byte of eight positions with a nonzero weight: the three operands' values, their quadratic result, and its byte
//!    and bit transposes into column bytes, staged register by register in a per-thread buffer;
//! 2. per staged register, every active lane byte's 16 matrices applied into accumulators held in
//!    registers (eight at a time on AVX2, all 16 with AVX-512), then one byte transpose back to
//!    field elements.
//!
//! The two-phase outer-product scheme follows hashmancer-keccak's GFNI kernels; the code here is
//! written for this crate's layout (16-instance packs, 128-bit weights).

#![allow(clippy::needless_range_loop)] // Preserve the donor's SIMD indexing.

use core::arch::x86_64::*;

use leanvm_verifier::keccak::{EMBED_BITS, PRODUCT_BITS};
use primitives::field::F128;

use super::PACKS;
use super::PAYLOAD_BITS;
use super::operands::OperandLayout;
use super::table_maps::interleave_planes;
use super::{BLOCK_WORDS, words};
use donor::rmfe::RMFE;
use std::sync::Arc;

/// Points a product is held at, a byte each.
const POINTS: usize = 6;
const _: () = assert!(PRODUCT_BITS <= 8 * POINTS && PAYLOAD_BITS == 8 * POINTS * PACKS);
/// Staged registers per active lane byte: 32 column bytes each, one per pack and bit of a value.
const STAGED: usize = PAYLOAD_BITS / 32;
/// Bytes of a weight.
const WEIGHT_BYTES: usize = 16;

type V = __m256i;

/// The GF2P8AFFINEQB source that turns the instruction into an 8x8 bit transpose of its matrix.
const BIT_TRANSPOSE: i64 = 0x8040_2010_0804_0201_u64 as i64;

/// The position that bit `i` of a column byte stands for, after the byte and bit transposes.
const COLUMN_BIT_POSITION: [usize; 8] = [7, 6, 5, 4, 3, 2, 1, 0];

/// The byte product: binary polynomials modulo `x^8 + x^4 + x^3 + x + 1`.
const fn gf_mul(a: u8, b: u8) -> u8 {
    let (mut a, mut product) = (a, 0);
    let mut i = 0;
    while i < 8 {
        if b >> i & 1 == 1 {
            product ^= a;
        }
        a = a << 1 ^ if a >> 7 == 1 { 0x1b } else { 0 };
        i += 1;
    }
    product
}

/// `POWERS[i][n]` is point `i` to the power `n`. A point is the least of its eight conjugates, the
/// roots of its irreducible, so no two share one; an element of a proper subfield has fewer.
const POWERS: [[u8; 8 * POINTS]; POINTS] = {
    let mut powers = [[1u8; 8 * POINTS]; POINTS];
    let (mut i, mut t) = (0, 0u8);
    while i < POINTS {
        t += 1;
        let (mut conjugate, mut least) = (t, true);
        let mut k = 1;
        while k < 8 {
            conjugate = gf_mul(conjugate, conjugate);
            least &= conjugate > t;
            k += 1;
        }
        if least {
            let mut n = 1;
            while n < 8 * POINTS {
                powers[i][n] = gf_mul(powers[i][n - 1], t);
                n += 1;
            }
            i += 1;
        }
    }
    powers
};

/// The value at point `i` of the polynomial with coefficient bits `p`.
const fn value(p: u32, i: usize) -> u8 {
    let (mut v, mut n) = (0, 0);
    while n < EMBED_BITS {
        if p >> n & 1 == 1 {
            v ^= POWERS[i][n];
        }
        n += 1;
    }
    v
}

/// The matrix of the affine byte map sending bit `i` of a byte to `images[i]`: the map reads
/// output bit `t` off matrix byte `7 - t`.
const fn byte_map(images: [u8; 8]) -> u64 {
    let mut matrix = 0u64;
    let mut t = 0;
    while t < 8 {
        let mut i = 0;
        while i < 8 {
            matrix |= ((images[i] >> t & 1) as u64) << (8 * (7 - t) + i);
            i += 1;
        }
        t += 1;
    }
    matrix
}

/// `EVAL[h][i]` sends byte `h` of a pack to its share of the value of the pack's embedding at
/// point `i`.
const EVAL: [[u64; POINTS]; 2] = {
    let mut maps = [[0u64; POINTS]; 2];
    let mut h = 0;
    while h < 2 {
        let mut i = 0;
        while i < POINTS {
            let mut images = [0u8; 8];
            let mut b = 0;
            while b < 8 {
                images[b] = value(RMFE.emb[8 * h + b], i);
                b += 1;
            }
            maps[h][i] = byte_map(images);
            i += 1;
        }
        h += 1;
    }
    maps
};

/// The value of `ones` at each point.
const ONES: [u8; POINTS] = {
    let mut ones = [0u8; POINTS];
    let mut i = 0;
    while i < POINTS {
        ones[i] = value(RMFE.ones, i);
        i += 1;
    }
    ones
};

/// `CRT[n]` is the mask of the value bits (bit `t` of the value at point `i` at bit `8 i + t`)
/// whose sum is coefficient `n`: row `n` of the inverse of the evaluation map on polynomials of
/// fewer than `8 * POINTS` coefficients, by Gauss-Jordan elimination.
const CRT: [u64; 8 * POINTS] = {
    const N: usize = 8 * POINTS;
    // Row `8 i + t` sends a polynomial to bit `t` of its value at point `i`, beside the row of the
    // identity that the row operations turn into the inverse's.
    let mut rows = [[0u64; 2]; N];
    let mut r = 0;
    while r < N {
        let mut n = 0;
        while n < N {
            rows[r][0] |= ((POWERS[r / 8][n] >> (r % 8) & 1) as u64) << n;
            n += 1;
        }
        rows[r][1] = 1 << r;
        r += 1;
    }
    let mut c = 0;
    while c < N {
        let mut p = c;
        while rows[p][0] >> c & 1 == 0 {
            p += 1;
        }
        let pivot = rows[p];
        rows.swap(p, c);
        let mut r = 0;
        while r < N {
            if r != c && rows[r][0] >> c & 1 == 1 {
                rows[r][0] ^= pivot[0];
                rows[r][1] ^= pivot[1];
            }
            r += 1;
        }
        c += 1;
    }
    let mut crt = [0u64; N];
    let mut n = 0;
    while n < N {
        crt[n] = rows[n][1];
        n += 1;
    }
    crt
};

/// `SLOT[q][8 i + t]` is the entry of [`Scratch::out`] holding bit `t` of pack `q`'s values at
/// point `i`. Value registers ([`evaluate`]) hold pack `16 s + 8 l + u` at byte `16 l + 8 s + u`,
/// and [`ProductSums::stage_lane_byte`] puts byte `16 l + 2 j + d` at qword `2 l + d` of register
/// `8 i + j`, whose byte `n` is entry `32 r + n`.
const SLOT: [[u16; 8 * POINTS]; PACKS] = {
    let mut slot = [[0u16; 8 * POINTS]; PACKS];
    let mut i = 0;
    while i < POINTS {
        let mut j = 0;
        while j < 8 {
            let mut l = 0;
            while l < 2 {
                let mut d = 0;
                while d < 2 {
                    let byte = 2 * j + d;
                    let q = 16 * (byte / 8) + 8 * l + byte % 8;
                    let mut t = 0;
                    while t < 8 {
                        slot[q][8 * i + t] = (32 * (8 * i + j) + 8 * (2 * l + d) + t) as u16;
                        t += 1;
                    }
                    d += 1;
                }
                l += 1;
            }
            j += 1;
        }
        i += 1;
    }
    slot
};

/// Per-lane byte shuffle of a pack's two bytes apart: the lane's low bytes, then its high ones.
const SPLIT: [u8; 32] = {
    let mut t = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        let j = i % 16;
        t[i] = if j < 8 {
            2 * j as u8
        } else {
            2 * (j - 8) as u8 + 1
        };
        i += 1;
    }
    t
};

/// The values of a block position's 32 packs' embeddings at each point: register `i` holds point
/// `i`, pack `16 s + 8 l + u` at byte `16 l + 8 s + u`.
#[inline(always)]
fn evaluate(words: &[u64; BLOCK_WORDS]) -> [V; POINTS] {
    // SAFETY: AVX2 and GFNI are enabled at compile time (module cfg); the loads are of the eight
    // words and of `SPLIT`.
    unsafe {
        let split = _mm256_loadu_si256(SPLIT.as_ptr().cast());
        let w0 = _mm256_shuffle_epi8(_mm256_loadu_si256(words.as_ptr().cast()), split);
        let w1 = _mm256_shuffle_epi8(_mm256_loadu_si256(words.as_ptr().add(4).cast()), split);
        let (low, high) = (_mm256_unpacklo_epi64(w0, w1), _mm256_unpackhi_epi64(w0, w1));
        std::array::from_fn(|i| {
            _mm256_xor_si256(
                _mm256_gf2p8affine_epi64_epi8(low, _mm256_set1_epi64x(EVAL[0][i] as i64), 0),
                _mm256_gf2p8affine_epi64_epi8(high, _mm256_set1_epi64x(EVAL[1][i] as i64), 0),
            )
        })
    }
}

/// Per pack, the coefficients of the weighted sums of its products, from the weighted sums of
/// their value bits (entry [`SLOT`]`[q][8 i + t]` of `sums`).
pub fn coefficients(sums: &[F128]) -> Vec<[F128; PRODUCT_BITS]> {
    let _span = tracing::info_span!("Product coefficients").entered();
    assert_eq!(sums.len(), PAYLOAD_BITS);
    parallel::map_collect(PACKS, |q| {
        let slot = &SLOT[q];
        let bits: [F128; 8 * POINTS] = std::array::from_fn(|r| sums[slot[r] as usize]);
        std::array::from_fn(|n| {
            let mut mask = CRT[n];
            let mut c = F128::ZERO;
            while mask != 0 {
                c += bits[mask.trailing_zeros() as usize];
                mask &= mask - 1;
            }
            c
        })
    })
}

/// Where staged register `r` of active lane byte `a` lies in the buffer (`n_active` active lane
/// bytes). With AVX-512 the register pairs `2 R`, `2 R + 1` are adjacent, lane byte after lane byte,
/// so phase 2 reads a pair with one load; otherwise each register's lane bytes are contiguous.
#[inline(always)]
const fn staged_index(r: usize, a: usize, n_active: usize) -> usize {
    if cfg!(all(target_feature = "avx512f", target_feature = "avx512bw")) {
        2 * ((r / 2) * n_active + a) + r % 2
    } else {
        r * n_active + a
    }
}

/// Bit `n` of a weight.
#[inline(always)]
fn bit(w: F128, n: usize) -> u8 {
    (w.to_limbs()[n / 64] >> (n % 64)) as u8 & 1
}

/// The 16 matrices of a lane byte's weights: `M_b` maps a column byte (bit `i` = position
/// `COLUMN_BIT_POSITION[i]`) to byte `b` of the sum of the weights it selects. An affine byte map
/// reads output bit `i` off matrix byte `7 - i`, whose bit `k` is then bit `8 b + i` of
/// `w[COLUMN_BIT_POSITION[k]]`.
fn lane_byte_matrices(w: &[F128]) -> [u64; WEIGHT_BYTES] {
    std::array::from_fn(|b| {
        (0..8).fold(0u64, |m, i| {
            let row = (0..8).fold(0u8, |row, k| {
                row | bit(w[COLUMN_BIT_POSITION[k]], 8 * b + i) << k
            });
            m | (row as u64) << (8 * (7 - i))
        })
    })
}

/// One layer's product sums by outer products: the weights' matrices, in the order the blocks visit
/// the lane bytes.
pub struct ProductSums {
    layout: Arc<OperandLayout>,
    active: Vec<Option<usize>>,
    cache_values: usize,
    /// Row bytes `(y, z / 8)` with a nonzero weight, and the mask of their active lanes `x`.
    /// The active lane bytes' matrices, in the order the row bytes visit them (`row_bytes`, then `x`).
    matrices: Vec<[u64; WEIGHT_BYTES]>,
}

/// A thread's buffers.
pub struct Scratch {
    values: Vec<[V; POINTS]>,
    /// The staged registers of a block, laid out by [`staged_index`].
    staged: Vec<V>,
    acc: Box<[[V; WEIGHT_BYTES]; STAGED]>,
    /// Per payload bit, its weighted sum's two words.
    pub out: Box<[[u64; 2]; PAYLOAD_BITS]>,
}

impl ProductSums {
    pub fn new(weights: &[F128], layout: Arc<OperandLayout>) -> Self {
        let _span = tracing::info_span!("Product maps").entered();
        assert!(weights.len().is_multiple_of(8));
        let lane_bytes: Vec<Option<[u64; WEIGHT_BYTES]>> =
            parallel::map_collect(weights.len() / 8, |o| {
                let w = &weights[8 * o..8 * o + 8];
                w.iter()
                    .any(|&x| x != F128::ZERO)
                    .then(|| lane_byte_matrices(w))
            });
        let mut matrices = Vec::new();
        let active = lane_bytes
            .into_iter()
            .map(|matrix| {
                matrix.map(|m| {
                    let index = matrices.len();
                    matrices.push(m);
                    index
                })
            })
            .collect::<Vec<_>>();
        let cache_values = 8
            * (1 + layout
                .product_batches
                .iter()
                .map(|b| b.inputs.len())
                .max()
                .unwrap_or(0));
        Self {
            layout,
            active,
            cache_values,
            matrices,
        }
    }

    pub fn scratch(&self) -> Scratch {
        self.scratch_with_cache(self.cache_values)
    }

    fn scratch_with_cache(&self, cache_values: usize) -> Scratch {
        // SAFETY: AVX2 is enabled at compile time.
        let zero = unsafe { _mm256_setzero_si256() };
        Scratch {
            values: vec![[zero; POINTS]; cache_values],
            staged: vec![zero; STAGED * self.matrices.len()],
            acc: Box::new([[zero; WEIGHT_BYTES]; STAGED]),
            out: Box::new([[0; 2]; PAYLOAD_BITS]),
        }
    }

    /// The weighted bit sums of a block (`BITS` positions of eight words) into `s.out`: entry
    /// [`SLOT`]`[q][8 i + t]` is `sum over j of weights[j] * bit t of product(q, j) at point i`.
    pub fn block_sums(&self, s: &mut Scratch, pool: &[u64]) {
        let n_active = self.matrices.len();
        self.stage(pool, &mut s.values, &mut s.staged, n_active);
        self.accumulate_rows(&s.staged, n_active, 0, &mut s.acc[..]);
        Self::to_field_elements(&s.acc, &mut s.out);
    }

    /// At small batches there are fewer blocks than workers. Stage each block
    /// once, then give disjoint accumulator rows to the same SIMD kernel.
    /// The caller uses this only below the worker count, bounding live scratch.
    pub fn partitioned_blocks(&self, pools: &[&[u64]], partitions: usize) -> Vec<Scratch> {
        let staging = tracing::info_span!("Product staging").entered();
        let allocation = tracing::info_span!("Product allocation").entered();
        let mut blocks = parallel::map_collect(pools.len(), |_| self.scratch_with_cache(0));
        drop(allocation);
        let destinations = blocks
            .iter_mut()
            .map(|s| parallel::SendPtr(s.staged.as_mut_ptr()))
            .collect::<Vec<_>>();
        let batches = self.layout.product_batches.len();
        let batch_stage = tracing::info_span!("Product batch stage").entered();
        parallel::map_reduce_with_state(
            pools.len() * batches,
            || {
                // SAFETY: this module is compiled only with AVX2 and GFNI.
                let zero = unsafe { _mm256_setzero_si256() };
                vec![[zero; POINTS]; self.cache_values]
            },
            || (),
            |cache, (), task| {
                let block = task / batches;
                let pool = pools[block];
                for (j, out) in cache[..8].iter_mut().enumerate() {
                    *out = evaluate(words(pool, j));
                }
                // SAFETY: each compiled batch owns disjoint output columns;
                // blocks own disjoint allocations. All buffers remain fixed
                // until the dispatch joins. The existing kernel writes only
                // those columns, at its unchanged staged_index offsets.
                unsafe {
                    self.stage_batch(
                        pool,
                        cache,
                        &self.layout.product_batches[task % batches],
                        destinations[block].0,
                        self.matrices.len(),
                    );
                }
            },
            |(), ()| (),
        );
        drop(batch_stage);
        drop(staging);
        // A pair of rows is one AVX-512 load; keep that boundary on AVX2 too.
        let rows = 2 * (STAGED / 2).div_ceil(partitions.max(1));
        {
            let _span = tracing::info_span!("Product accumulation").entered();
            let mut jobs = blocks
                .iter_mut()
                .flat_map(|s| {
                    let staged = s.staged.as_slice();
                    s.acc
                        .chunks_mut(rows)
                        .enumerate()
                        .map(move |(i, acc)| (staged, i * rows, acc))
                })
                .collect::<Vec<_>>();
            parallel::chunks_mut(&mut jobs, 1, |_, jobs| {
                let (staged, start, acc) = &mut jobs[0];
                self.accumulate_rows(staged, self.matrices.len(), *start, acc);
            });
        }
        parallel::chunks_mut(&mut blocks, 1, |_, blocks| {
            let s = &mut blocks[0];
            Self::to_field_elements(&s.acc, &mut s.out);
        });
        blocks
    }

    /// Phase 1: every active lane byte's column bytes into `staged[staged_index(r, a, n_active)]`.
    fn stage(&self, pool: &[u64], cache: &mut [[V; POINTS]], staged: &mut [V], n_active: usize) {
        assert!(staged.len() >= STAGED * n_active);
        for (j, out) in cache[..8].iter_mut().enumerate() {
            *out = evaluate(words(pool, j));
        }
        for batch in &self.layout.product_batches {
            // SAFETY: staged has every active column and every STAGED row.
            unsafe {
                self.stage_batch(pool, cache, batch, staged.as_mut_ptr(), n_active);
            }
        }
    }

    /// The donor stage body, restricted to one existing cache-bounded batch.
    /// `staged` must hold every active column for all STAGED rows; the caller
    /// exclusively owns the batch's output columns during these writes.
    unsafe fn stage_batch(
        &self,
        pool: &[u64],
        cache: &mut [[V; POINTS]],
        batch: &super::operands::ProductBatch,
        staged: *mut V,
        n_active: usize,
    ) {
        for (local, &group) in batch.inputs.iter().enumerate() {
            for k in 0..8 {
                cache[8 * (1 + local) + k] = evaluate(words(pool, 8 * group + k));
            }
        }
        for column in &batch.columns {
            let Some(output) = self.active[column.output] else {
                continue;
            };
            let e = std::array::from_fn(|side| {
                std::array::from_fn(|k| &cache[column.sources[side][k]])
            });
            // SAFETY: output is an active column and staged holds all STAGED registers per column.
            unsafe {
                Self::stage_lane_byte(e, &column.constants, &cache[0], staged, output, n_active);
            }
        }
    }

    /// The column bytes of one lane byte's products, from the values of its three factors'
    /// embeddings (`e[f][k][i]`: factor `f`, position `k`, point `i`): register `8 i + j` holds, in
    /// qword `2 l + d`, the column byte of each bit of the products' values at point `i` for the
    /// pack at byte `16 l + 2 j + d` of a value register ([`SLOT`]).
    ///
    /// # Safety
    /// AVX2 and GFNI; `staged + staged_index(r, a, n_active)` writable for `r < STAGED`.
    #[inline(always)]
    unsafe fn stage_lane_byte(
        e: [[&[V; POINTS]; 8]; 3],
        constants: &[[bool; 8]; 3],
        mask: &[V; POINTS],
        staged: *mut V,
        a: usize,
        n_active: usize,
    ) {
        unsafe {
            let bit_transpose = _mm256_set1_epi64x(BIT_TRANSPOSE);
            for i in 0..POINTS {
                let ones = _mm256_set1_epi8(ONES[i] as i8);
                let p: [V; 8] = std::array::from_fn(|k| {
                    let [a, b, c] = std::array::from_fn(|side| {
                        if constants[side][k] {
                            _mm256_xor_si256(e[side][k][i], mask[i])
                        } else {
                            e[side][k][i]
                        }
                    });
                    _mm256_xor_si256(_mm256_gf2p8mul_epi8(a, b), _mm256_gf2p8mul_epi8(c, ones))
                });
                // 8x32 byte transpose: qword `d` of lane `l` of `w[j]` holds byte `16 l + 2 j + d` of each position.
                let w = interleave_planes!(
                    p,
                    _mm256_unpacklo_epi8,
                    _mm256_unpackhi_epi8,
                    _mm256_unpacklo_epi16,
                    _mm256_unpackhi_epi16,
                    _mm256_unpacklo_epi32,
                    _mm256_unpackhi_epi32
                );
                for (j, w) in w.into_iter().enumerate() {
                    *staged.add(staged_index(8 * i + j, a, n_active)) =
                        _mm256_gf2p8affine_epi64_epi8(bit_transpose, w, 0);
                }
            }
        }
    }

    /// Phase 2: per staged register, every active lane byte through its 16 matrices, eight
    /// accumulators at a time in registers.
    #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw")))]
    fn accumulate_rows(
        &self,
        staged: &[V],
        n_active: usize,
        start: usize,
        acc: &mut [[V; WEIGHT_BYTES]],
    ) {
        assert!(staged.len() >= STAGED * n_active);
        assert!(start + acc.len() <= STAGED);
        for (r, acc) in acc.iter_mut().enumerate() {
            let r = start + r;
            for b0 in (0..WEIGHT_BYTES).step_by(8) {
                // SAFETY: AVX2 and GFNI are enabled at compile time (module cfg), and
                // `staged_index(r, a, n_active) < STAGED * n_active <= staged.len()` (asserted).
                unsafe {
                    let mut a8 = [_mm256_setzero_si256(); 8];
                    for (a, m) in self.matrices.iter().enumerate() {
                        let column = staged.get_unchecked(staged_index(r, a, n_active));
                        for (o, ao) in a8.iter_mut().enumerate() {
                            let g = _mm256_gf2p8affine_epi64_epi8(
                                *column,
                                _mm256_set1_epi64x(m[b0 + o] as i64),
                                0,
                            );
                            *ao = _mm256_xor_si256(*ao, g);
                        }
                    }
                    acc[b0..b0 + 8].copy_from_slice(&a8);
                }
            }
        }
    }

    /// Phase 2 with AVX-512: per pair of staged registers (one 512-bit load), every active lane byte
    /// through its 16 matrices, all 16 accumulators in registers, two lane bytes per three-way XOR.
    #[cfg(all(target_feature = "avx512f", target_feature = "avx512bw"))]
    fn accumulate_rows(
        &self,
        staged: &[V],
        n_active: usize,
        start: usize,
        acc: &mut [[V; WEIGHT_BYTES]],
    ) {
        assert!(staged.len() >= STAGED * n_active);
        assert!(
            start.is_multiple_of(2) && acc.len().is_multiple_of(2) && start + acc.len() <= STAGED
        );
        let matrices = &self.matrices;
        for pair in 0..acc.len() / 2 {
            let source_pair = start / 2 + pair;
            // SAFETY: AVX-512F/BW and GFNI are enabled at compile time; lane byte `a`'s registers
            // `2 pair`, `2 pair + 1` are the 64 bytes at `staged_index(2 pair, a, n_active)`
            // (asserted size).
            unsafe {
                let ld = |a: usize| {
                    _mm512_loadu_si512(
                        staged
                            .as_ptr()
                            .add(staged_index(2 * source_pair, a, n_active))
                            .cast(),
                    )
                };
                let bc = |m: u64| _mm512_set1_epi64(m as i64);
                let mut sums = [_mm512_setzero_si512(); WEIGHT_BYTES];
                let mut a = 0;
                while a + 1 < n_active {
                    let (c0, c1, m0, m1) = (ld(a), ld(a + 1), &matrices[a], &matrices[a + 1]);
                    for (b, ab) in sums.iter_mut().enumerate() {
                        let g0 = _mm512_gf2p8affine_epi64_epi8(c0, bc(m0[b]), 0);
                        let g1 = _mm512_gf2p8affine_epi64_epi8(c1, bc(m1[b]), 0);
                        *ab = _mm512_ternarylogic_epi64(*ab, g0, g1, 0x96);
                    }
                    a += 2;
                }
                if a < n_active {
                    let (c0, m0) = (ld(a), &matrices[a]);
                    for (b, ab) in sums.iter_mut().enumerate() {
                        *ab =
                            _mm512_xor_si512(*ab, _mm512_gf2p8affine_epi64_epi8(c0, bc(m0[b]), 0));
                    }
                }
                // The low half is staged register `2 pair`, the high one `2 pair + 1`.
                for (b, ab) in sums.iter().enumerate() {
                    acc[2 * pair][b] = _mm512_castsi512_si256(*ab);
                    acc[2 * pair + 1][b] = _mm512_extracti64x4_epi64::<1>(*ab);
                }
            }
        }
    }

    /// The accumulators as field elements: register `r`'s accumulator `b` byte `n` is byte `b` of
    /// payload bit `32 r + n`'s sum.
    fn to_field_elements(acc: &[[V; WEIGHT_BYTES]; STAGED], out: &mut [[u64; 2]; PAYLOAD_BITS]) {
        for (r, acc) in acc.iter().enumerate() {
            // SAFETY: AVX2 is enabled at compile time; each store writes one 16-byte `[u64; 2]` entry.
            unsafe {
                let mut sums = *acc;
                primitives::bits::transpose_bytes16x16_per_lane256(&mut sums);
                // sums[k] lane l: the 16 bytes of payload bit 32 r + 16 l + k.
                for (k, &sum) in sums.iter().enumerate() {
                    let halves = [
                        _mm256_castsi256_si128(sum),
                        _mm256_extracti128_si256::<1>(sum),
                    ];
                    for (l, v) in halves.into_iter().enumerate() {
                        _mm_storeu_si128(out[32 * r + 16 * l + k].as_mut_ptr().cast(), v);
                    }
                }
            }
        }
    }
}
