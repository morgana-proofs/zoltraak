// SPDX-License-Identifier: MIT OR Apache-2.0
// Copied from LeanVM experimental keccak_gkr/skip_gfni.rs; one generic AND term replaces five chi terms.
//! The four bit-level rounds' sums over a block, on residues (GFNI, with AVX-512 or AVX2): per
//! [`slot`], the polynomial [`skip_row`](crate::kernels::skip_row) sums over the block.
//!
//! A row's term `w[x] e[x + 1] e[x + 2]`, a weight of 128 coefficients times two embeddings of 24,
//! has degree at most `127 + 23 + 23 = 173`, and so has a block's sum. A binary polynomial of degree
//! below 192 is fixed by its residues modulo 24 distinct irreducibles of degree 8, whose product has
//! degree 192. Its residue modulo one is its value at a root in GF(2^8), the field of GF2P8MULB: a
//! byte, where a sum is a XOR and a product a byte product. Of the 30 irreducibles of degree 8,
//! [`POWERS`] takes a root of 24, three registers of eight with AVX-512, six of four with AVX2.
//!
//! So nothing is a carry-less product: affine byte maps send the witness's bytes and the weights' to
//! residues ([`EVAL`], [`WEIGHT`]), and a slot's products are byte products. Once a block, a slot's
//! residues are summed over its eight slices and affine byte maps send them back to coefficients
//! ([`CRT`], the inverse of the residue map).

#![allow(clippy::needless_range_loop)] // Preserve the donor's SIMD indexing.

use core::arch::x86_64::*;

use leanvm_verifier::keccak::EMBED_BITS;

use donor::kernels::{GROUP, SLOTS, slot};
use donor::rmfe::RMFE;

cfg_select! {
    target_feature = "avx512f" => { type V = __m512i; }
    _ => { type V = __m256i; }
}
/// Quadwords of a [`V`].
const LANES: usize = size_of::<V>() / 8;

/// Points a polynomial is held at.
const POINTS: usize = 24;
const _: () = assert!(
    127 + 2 * (EMBED_BITS - 1) < 8 * POINTS,
    "a slot's sum has more coefficients than the points fix"
);
/// Registers of a value: a point to a quadword, a slice to a byte.
const RESIDUES: usize = POINTS / LANES;
/// Words of a block's sum at a slot, a polynomial of fewer than `8 * POINTS` coefficients.
const WORDS: usize = POINTS / 8;

/// `$zmm` with AVX-512, else `$ymm`.
macro_rules! width {
    ($zmm:expr, $ymm:expr $(,)?) => {
        // SAFETY: the module's cfg enables AVX2 and GFNI, and the AVX-512 arm's AVX-512F.
        unsafe {
            cfg_select! {
                target_feature = "avx512f" => { $zmm }
                _ => { $ymm }
            }
        }
    };
}

/// `x` in every quadword.
#[inline(always)]
fn splat(x: u64) -> V {
    width!(_mm512_set1_epi64(x as i64), _mm256_set1_epi64x(x as i64))
}

#[inline(always)]
fn load(words: &[u64; LANES]) -> V {
    let p = words.as_ptr().cast();
    // SAFETY (with `width!`'s): `p` is to one `V`, which an unaligned load reads.
    width!(_mm512_loadu_si512(p), _mm256_loadu_si256(p))
}

#[inline(always)]
fn store(v: V) -> [u64; LANES] {
    let mut words = [0; LANES];
    let p = words.as_mut_ptr().cast();
    // SAFETY (with `width!`'s): `p` is to one `V`, which an unaligned store writes.
    width!(_mm512_storeu_si512(p, v), _mm256_storeu_si256(p, v));
    words
}

#[inline(always)]
fn xor(a: V, b: V) -> V {
    width!(_mm512_xor_si512(a, b), _mm256_xor_si256(a, b))
}

/// Each byte of `bytes` through the affine byte map of its quadword of `matrices`.
#[inline(always)]
fn map(bytes: V, matrices: V) -> V {
    width!(
        _mm512_gf2p8affine_epi64_epi8(bytes, matrices, 0),
        _mm256_gf2p8affine_epi64_epi8(bytes, matrices, 0),
    )
}

/// The byte products.
#[inline(always)]
fn mul(a: V, b: V) -> V {
    width!(_mm512_gf2p8mul_epi8(a, b), _mm256_gf2p8mul_epi8(a, b))
}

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

/// A GF(2)-linear map from a byte to a byte per point (or per byte of a polynomial), as affine
/// byte maps: quadword `k` of register `m` is the matrix to byte `LANES * m + k`, which a register
/// applies to eight bytes at once.
type Maps = [[u64; LANES]; RESIDUES];

/// `EVAL[h]` sends byte `h` of a pack to the residues of its share of the pack's embedding.
const EVAL: [Maps; 2] = {
    let mut maps = [[[0u64; LANES]; RESIDUES]; 2];
    let mut h = 0;
    while h < 2 {
        let mut i = 0;
        while i < POINTS {
            let mut images = [0u8; 8];
            let mut c = 0;
            while c < 8 * EMBED_BITS {
                let (b, n) = (c / EMBED_BITS, c % EMBED_BITS);
                if RMFE.emb[8 * h + b] >> n & 1 == 1 {
                    images[b] ^= POWERS[i][n];
                }
                c += 1;
            }
            maps[h][i / LANES][i % LANES] = byte_map(images);
            i += 1;
        }
        h += 1;
    }
    maps
};

/// `WEIGHT[a]` sends byte `a` of a weight, a polynomial of 128 coefficients, to its residues.
const WEIGHT: [Maps; 16] = {
    let mut maps = [[[0u64; LANES]; RESIDUES]; 16];
    let mut a = 0;
    while a < 16 {
        let mut i = 0;
        while i < POINTS {
            let mut images = [0u8; 8];
            let mut b = 0;
            while b < 8 {
                images[b] = POWERS[i][8 * a + b];
                b += 1;
            }
            maps[a][i / LANES][i % LANES] = byte_map(images);
            i += 1;
        }
        a += 1;
    }
    maps
};

/// `CRT[i]` sends the residue at point `i` to the bytes of the polynomial of fewer than
/// `8 * POINTS` coefficients with that residue and zero at the other points: column `i` of the
/// inverse of the residue map on such polynomials, by Gauss-Jordan elimination.
const CRT: [Maps; POINTS] = {
    const N: usize = 8 * POINTS;
    // Row `8 i + t` sends a polynomial to bit `t` of its residue at point `i`, beside the row of
    // the identity that the row operations turn into the inverse's.
    let mut rows = [[0u64; 2 * WORDS]; N];
    let mut r = 0;
    while r < N {
        let mut n = 0;
        while n < N {
            rows[r][n / 64] |= ((POWERS[r / 8][n] >> (r % 8) & 1) as u64) << (n % 64);
            n += 1;
        }
        rows[r][WORDS + r / 64] |= 1 << (r % 64);
        r += 1;
    }
    let mut c = 0;
    while c < N {
        let mut p = c;
        while rows[p][c / 64] >> (c % 64) & 1 == 0 {
            p += 1;
        }
        let pivot = rows[p];
        rows.swap(p, c);
        let mut r = 0;
        while r < N {
            if r != c && rows[r][c / 64] >> (c % 64) & 1 == 1 {
                let mut k = 0;
                while k < 2 * WORDS {
                    rows[r][k] ^= pivot[k];
                    k += 1;
                }
            }
            r += 1;
        }
        c += 1;
    }
    // Row `n` sends the residues to coefficient `n`: bit `n % 8` of byte `n / 8`, which a map
    // reads off matrix byte `7 - n % 8`.
    let mut maps = [[[0u64; LANES]; RESIDUES]; POINTS];
    let mut n = 0;
    while n < N {
        let mut r = 0;
        while r < N {
            let bit = rows[n][WORDS + r / 64] >> (r % 64) & 1;
            maps[r / 8][n / 8 / LANES][n / 8 % LANES] |= bit << (8 * (7 - n % 8) + r % 8);
            r += 1;
        }
        n += 1;
    }
    maps
};

/// The bytes an affine byte map `x` sends to the transpose of `x`: byte `7 - t` of
/// `map(splat(COLUMNS), x)` holds bit `t` of each byte of `x`.
const COLUMNS: u64 = 0x0102_0408_1020_4080;

/// Eight rows of 32 bytes, transposed: byte `z` of quadword `b` is byte `b` of row `z`. Three
/// rounds of interleaving, of bytes, pairs and fours, leave each 128-bit half in its own place.
#[inline(always)]
fn transpose_bytes(rows: [[u64; 4]; 8]) -> [u64; 32] {
    // SAFETY: AVX2 is enabled at compile time (the module's cfg); each load is of a row, and each
    // store of a half register into two of the 32 words.
    unsafe {
        let rows: [__m256i; 8] = rows.map(|row| _mm256_loadu_si256(row.as_ptr().cast()));
        let a: [__m256i; 8] = std::array::from_fn(|i| {
            if i % 2 == 0 {
                _mm256_unpacklo_epi8(rows[i], rows[i + 1])
            } else {
                _mm256_unpackhi_epi8(rows[i - 1], rows[i])
            }
        });
        // `b[4 r + c]`, in lane `l`: bytes `16 l + 4 c ..` of rows `4 r ..`.
        let b: [__m256i; 8] = std::array::from_fn(|i| {
            let (r, c) = (i / 4, i % 4);
            let (x, y) = (a[4 * r + c / 2], a[4 * r + 2 + c / 2]);
            if c % 2 == 0 {
                _mm256_unpacklo_epi16(x, y)
            } else {
                _mm256_unpackhi_epi16(x, y)
            }
        });
        // Register `d` holds bytes `2 d, 2 d + 1` of the rows, then bytes `16 + 2 d, 17 + 2 d`.
        let mut out = [0u64; 32];
        for d in 0..8 {
            let (x, y) = (b[d / 2], b[4 + d / 2]);
            let v = if d % 2 == 0 {
                _mm256_unpacklo_epi32(x, y)
            } else {
                _mm256_unpackhi_epi32(x, y)
            };
            _mm256_storeu2_m128i(
                out.as_mut_ptr().add(16 + 2 * d).cast(),
                out.as_mut_ptr().add(2 * d).cast(),
                v,
            );
        }
        out
    }
}

/// `acc += maps(b)` for each byte `b` of `bytes`, kept in `b`'s byte of every quadword.
#[inline(always)]
fn add_mapped(acc: &mut [V; RESIDUES], bytes: u64, maps: &Maps) {
    let bytes = splat(bytes);
    for (acc, matrices) in acc.iter_mut().zip(maps) {
        *acc = xor(*acc, map(bytes, load(matrices)));
    }
}

/// [`extend_group`](super::kernels::extend_group) on registers, for `F` groups at once:
/// `output(i, values)` takes output `i` of every group. The nine vectors of four are made one at a
/// time and passed straight to `output`, so nothing is stored.
#[inline(always)]
fn extend_full<const F: usize>(v: &[[V; GROUP]; F], mut output: impl FnMut(usize, [V; F])) {
    for k in 0..9 {
        // Vector `k` of each group: one of its four, or a sum of them.
        let w: [[V; 4]; F] = std::array::from_fn(|f| {
            std::array::from_fn(|l| {
                let q = |k: usize| v[f][4 * k + l];
                match k {
                    0..4 => q(k),
                    4 => xor(q(0), q(1)),
                    5 => xor(q(2), q(3)),
                    6 => xor(q(0), q(2)),
                    7 => xor(q(1), q(3)),
                    _ => xor(xor(q(0), q(1)), xor(q(2), q(3))),
                }
            })
        });
        if k >= 4 {
            for l in 0..4 {
                output(4 * (k - 4) + l, w.map(|w| w[l]));
            }
        }
        let low = w.map(|w| {
            [
                xor(w[0], w[1]),
                xor(w[2], w[3]),
                xor(w[0], w[2]),
                xor(w[1], w[3]),
            ]
        });
        for l in 0..4 {
            output(20 + 4 * k + l, low.map(|low| low[l]));
        }
        output(56 + k, low.map(|low| xor(low[0], low[1])));
    }
}

// The same XOR extension on a short live prefix. The full16-pack case keeps
// the donor's unrolled butterfly; shorter cases omit virtual-zero coordinates.
#[inline(always)]
fn extend8<const F: usize, const G: usize>(v: &[[V; G]; F], mut output: impl FnMut(usize, [V; F])) {
    if G == GROUP {
        let full = v.as_flattened().as_chunks::<GROUP>().0.try_into().unwrap();
        extend_full(full, output);
        return;
    }
    // The donor's two-variable XOR butterfly, restricted to the live arity.
    let two = |w: [V; 4]| {
        let low = [
            xor(w[0], w[1]),
            xor(w[2], w[3]),
            xor(w[0], w[2]),
            xor(w[1], w[3]),
        ];
        [low[0], low[1], low[2], low[3], xor(low[0], low[1])]
    };
    match G {
        2 => output(0, std::array::from_fn(|f| xor(v[f][0], v[f][1]))),
        4 => {
            let mixed: [[V; 5]; F] = std::array::from_fn(|f| two(std::array::from_fn(|q| v[f][q])));
            for i in 0..5 {
                output(i, std::array::from_fn(|f| mixed[f][i]));
            }
        }
        8 => {
            for half in 0..2 {
                let mixed: [[V; 5]; F] =
                    std::array::from_fn(|f| two(std::array::from_fn(|q| v[f][4 * half + q])));
                for i in 0..5 {
                    output(5 * half + i, std::array::from_fn(|f| mixed[f][i]));
                }
            }
            let w: [[V; 4]; F] =
                std::array::from_fn(|f| std::array::from_fn(|q| xor(v[f][q], v[f][4 + q])));
            let mixed = w.map(two);
            for i in 0..9 {
                output(
                    10 + i,
                    std::array::from_fn(|f| match i {
                        0 => w[f][0],
                        1 => w[f][1],
                        2 => mixed[f][0],
                        3 => w[f][2],
                        4 => w[f][3],
                        5 => mixed[f][1],
                        6 => mixed[f][2],
                        7 => mixed[f][3],
                        _ => mixed[f][4],
                    }),
                );
            }
        }
        _ => unreachable!("short skip arity"),
    }
}

#[inline(always)]
fn output_slot<const S: usize>(half: usize, i: usize) -> usize {
    if S == SLOTS { slot(half, i) } else { i }
}

/// The donor's two-factor extension and residue kernels, applied to a generic factor graph.
/// Each pivot multiplies the sum of its incident weighted neighbors. Affine masks are another
/// shared factor, and need no mixed contribution on an entirely active or inactive half-block.
pub struct SkipBlock<'a, const G: usize = GROUP, const S: usize = SLOTS> {
    kernel: &'a SkipKernel,
    acc: [[V; S]; RESIDUES],
    sums: [[u64; WORDS]; S],
    values: [[V; G]; 8],
    cache: Vec<[u64; 32]>,
    operands: Vec<V>,
    cycle_bytes: [[u64; 32]; 8],
}
pub struct SkipKernel {
    cache_groups: usize,
    cycles: Vec<Cycle>,
    batches: Vec<CofactorBatch>,
    masks: Vec<Source>,
}

struct Cycle {
    sources: Vec<[usize; 8]>,
    weights: Vec<[V; RESIDUES]>,
}

struct Source {
    indices: [usize; 8],
    group: usize,
    weights: [V; RESIDUES],
}
struct CofactorBatch {
    sources: Vec<[usize; 8]>,
    groups: Vec<Cofactor>,
}
struct Cofactor {
    pivot: usize,
    terms: Vec<Source>,
}

fn selected<'a, T>(values: &'a [T], offset: usize, work: &std::ops::Range<usize>) -> &'a [T] {
    let start = work.start.saturating_sub(offset).min(values.len());
    let end = work.end.saturating_sub(offset).min(values.len());
    &values[start..end]
}

fn weight_residues(weights: [[u64; 2]; 8]) -> [V; RESIDUES] {
    let mut residues = [splat(0); RESIDUES];
    let bytes = transpose_bytes(weights.map(|w| [w[0], w[1], 0, 0]));
    for (&bytes, maps) in bytes.iter().zip(&WEIGHT) {
        add_mapped(&mut residues, bytes, maps);
    }
    residues
}

impl Source {
    fn new(indices: [usize; 8], weights: [[u64; 2]; 8]) -> Self {
        let group = if indices[0].is_multiple_of(8) && (0..8).all(|k| indices[k] == indices[0] + k)
        {
            indices[0] / 8
        } else {
            usize::MAX
        };
        Self {
            indices,
            group,
            weights: weight_residues(weights),
        }
    }
}

#[inline(always)]
fn evaluate_bytes<const G: usize>(bytes: &[u64; 32], m: usize) -> [V; G] {
    let maps = [0, 1].map(|h| load(&EVAL[h][m]));
    std::array::from_fn(|q| {
        let [low, high] = [0, 1].map(|h| map(splat(bytes[2 * q + h]), maps[h]));
        xor(low, high)
    })
}

#[inline(always)]
fn run_cofactors<const F: usize, const G: usize, const S: usize>(
    acc: &mut [[V; S]; RESIDUES],
    values: &mut [[V; G]; F],
    cache: &[[u64; 32]],
    operands: &mut [V],
    groups: &[Cofactor],
    half: usize,
) {
    for m in 0..RESIDUES {
        let maps = [0, 1].map(|h| load(&EVAL[h][m]));
        for q in 0..G {
            for (out, bytes) in operands.iter_mut().zip(cache) {
                let [lo, hi] = [0, 1].map(|h| map(splat(bytes[2 * q + h]), maps[h]));
                *out = xor(lo, hi);
            }
            for (f, group) in groups.iter().enumerate() {
                values[2 * f][q] = operands[group.pivot];
                let mut cofactor = splat(0);
                for term in &group.terms {
                    cofactor = xor(cofactor, mul(operands[term.group], term.weights[m]));
                }
                values[2 * f + 1][q] = cofactor;
            }
        }
        // Identical to the donor: one pair at a time on AVX2 avoids register spills.
        if cfg!(target_feature = "avx512f") {
            extend8(values, |i, factors| {
                let mut sum = splat(0);
                for pair in factors.as_chunks::<2>().0 {
                    sum = xor(sum, mul(pair[0], pair[1]));
                }
                acc[m][output_slot::<S>(half, i)] = xor(acc[m][output_slot::<S>(half, i)], sum);
            });
        } else {
            for pair in values.as_chunks::<2>().0 {
                extend8(pair, |i, [a, b]| {
                    acc[m][output_slot::<S>(half, i)] =
                        xor(acc[m][output_slot::<S>(half, i)], mul(a, b));
                });
            }
        }
    }
}

// The donor's unrolled cofactor kernel on an arbitrary short path/cycle. Public IDs and
// edge order have already been normalized; only the local arity is a specialization.
#[inline(always)]
fn run_cycle<const N: usize, const F: usize, const G: usize, const S: usize>(
    acc: &mut [[V; S]; RESIDUES],
    values: &mut [[V; G]; F],
    bytes: &[[u64; 32]; N],
    weights: &[[V; RESIDUES]; N],
    half: usize,
) {
    for m in 0..RESIDUES {
        let maps = [0, 1].map(|h| load(&EVAL[h][m]));
        let w: [V; N] = std::array::from_fn(|j| weights[j][m]);
        for q in 0..G {
            let e: [V; N] = std::array::from_fn(|j| {
                let [lo, hi] = [0, 1].map(|h| map(splat(bytes[j][2 * q + h]), maps[h]));
                xor(lo, hi)
            });
            for f in 0..N / 2 {
                let p = (2 * (f + 1)) % N;
                let previous = (p + N - 1) % N;
                values[2 * f][q] = e[p];
                values[2 * f + 1][q] =
                    xor(mul(e[previous], w[previous]), mul(e[(p + 1) % N], w[p]));
            }
            if N % 2 == 1 {
                values[F - 2][q] = e[0];
                values[F - 1][q] = mul(e[1 % N], w[0]);
            }
        }
        if cfg!(target_feature = "avx512f") {
            extend8(values, |i, factors| {
                let mut sum = splat(0);
                for pair in factors.as_chunks::<2>().0 {
                    sum = xor(sum, mul(pair[0], pair[1]));
                }
                acc[m][output_slot::<S>(half, i)] = xor(acc[m][output_slot::<S>(half, i)], sum);
            });
        } else {
            for pair in values.as_chunks::<2>().0 {
                extend8(pair, |i, [a, b]| {
                    acc[m][output_slot::<S>(half, i)] =
                        xor(acc[m][output_slot::<S>(half, i)], mul(a, b));
                });
            }
        }
    }
}

impl SkipKernel {
    /// Independent linear contributions to the residue accumulator.
    pub fn work_items(&self) -> usize {
        self.cycles.len() + self.batches.len() + self.masks.len()
    }

    /// Bound scratch by the small-batch worker fan-out. Merge residues first,
    /// then use the unchanged CRT kernel once per original block.
    pub fn partitioned_blocks(&self, pools: &[&[u64]], parts: usize) -> Vec<Box<SkipBlock<'_>>> {
        let mut blocks = parallel::map_collect(pools.len() * parts, |task| {
            let mut block = self.scratch();
            block.accumulate_partition(pools[task / parts], task % parts, parts);
            block
        });
        parallel::chunks_mut(&mut blocks, parts, |_, blocks| {
            let (first, rest) = blocks.split_first_mut().unwrap();
            for other in rest {
                for (row, other) in first.acc.iter_mut().zip(&other.acc) {
                    for (out, &value) in row.iter_mut().zip(other) {
                        *out = xor(*out, value);
                    }
                }
            }
        });
        let mut jobs = blocks
            .chunks_mut(parts)
            .flat_map(|block| {
                let first = &mut block[0];
                let acc = &first.acc;
                first
                    .sums
                    .chunks_mut(8)
                    .enumerate()
                    .map(move |(group, out)| (acc, group, out))
            })
            .collect::<Vec<_>>();
        parallel::chunks_mut(&mut jobs, 1, |_, job| {
            let (acc, group, out) = &mut job[0];
            reconstruct_group(acc, *group, out);
        });
        drop(jobs);
        blocks
            .into_iter()
            .enumerate()
            .filter_map(|(i, block)| (i % parts == 0).then_some(block))
            .collect()
    }

    pub fn new(
        weights: &[[u64; 2]],
        layout: &super::operands::OperandLayout,
        needs_mask: bool,
    ) -> Self {
        Self::new_with(weights, layout, needs_mask, super::dispatch::Dispatch::Pool)
    }

    pub(super) fn new_with(
        weights: &[[u64; 2]],
        layout: &super::operands::OperandLayout,
        needs_mask: bool,
        dispatch: super::dispatch::Dispatch,
    ) -> Self {
        let _span = tracing::info_span!("Skip maps").entered();
        let cycles = dispatch.map(layout.cycles.len(), |i| {
            let cycle = &layout.cycles[i];
            Cycle {
                sources: cycle.sources.clone(),
                weights: cycle
                    .weights
                    .iter()
                    .map(|ws| {
                        weight_residues(ws.map(|i| weights.get(i).copied().unwrap_or([0; 2])))
                    })
                    .collect(),
            }
        });
        let mut groups = dispatch.map(layout.cofactors.len(), |i| {
            let tile = &layout.cofactors[i];
            Some(Cofactor {
                pivot: tile.pivot,
                terms: tile
                    .terms
                    .iter()
                    .map(|edges| {
                        Source::new(
                            edges.map(|e| e.other),
                            edges.map(|e| weights.get(e.weight).copied().unwrap_or([0; 2])),
                        )
                    })
                    .collect(),
            })
        });
        let batches = layout
            .cofactor_batches
            .iter()
            .map(|batch| {
                let mut sources = batch
                    .inputs
                    .iter()
                    .map(|&g| std::array::from_fn(|k| 8 * g + k))
                    .collect::<Vec<_>>();
                let groups = batch
                    .operations
                    .iter()
                    .map(|&i| {
                        let mut group = groups[i].take().unwrap();
                        group.pivot = batch.inputs.binary_search(&group.pivot).unwrap();
                        for term in &mut group.terms {
                            if term.group != usize::MAX {
                                term.group = batch.inputs.binary_search(&term.group).unwrap();
                            } else {
                                term.group = sources
                                    .iter()
                                    .position(|s| *s == term.indices)
                                    .unwrap_or_else(|| {
                                        let i = sources.len();
                                        sources.push(term.indices);
                                        i
                                    });
                            }
                        }
                        group
                    })
                    .collect();
                CofactorBatch { sources, groups }
            })
            .collect::<Vec<_>>();
        let cache_groups = batches.iter().map(|b| b.sources.len()).max().unwrap_or(0);
        let mask_weights = if needs_mask {
            super::cofactors::mask_weights(&layout.views, weights, layout.pool_width)
        } else {
            Vec::new()
        };
        let mask_groups = mask_weights
            .as_chunks::<8>()
            .0
            .iter()
            .enumerate()
            .filter(|(_, w)| w.iter().any(|&w| w != [0; 2]))
            .collect::<Vec<_>>();
        let masks = dispatch.map(mask_groups.len(), |i| {
            let (g, &weights) = mask_groups[i];
            Source::new(std::array::from_fn(|k| 8 * g + k), weights)
        });
        Self {
            cache_groups,
            cycles,
            batches,
            masks,
        }
    }
    pub fn compact_scratch<const G: usize, const S: usize>(&self) -> Box<SkipBlock<'_, G, S>> {
        assert!(G.is_power_of_two() && G <= GROUP && S.is_multiple_of(8));
        Box::new(SkipBlock {
            kernel: self,
            acc: [[splat(0); S]; RESIDUES],
            sums: [[0; WORDS]; S],
            values: [[splat(0); G]; 8],
            cache: vec![[0; 32]; self.cache_groups],
            operands: vec![splat(0); self.cache_groups],
            cycle_bytes: [[0; 32]; 8],
        })
    }

    pub fn scratch(&self) -> Box<SkipBlock<'_>> {
        Box::new(SkipBlock {
            kernel: self,
            acc: [[splat(0); SLOTS]; RESIDUES],
            sums: [[0; WORDS]; SLOTS],
            values: [[splat(0); GROUP]; 8],
            cache: vec![[0u64; 32]; self.cache_groups],
            operands: vec![splat(0); self.cache_groups],
            cycle_bytes: [[0; 32]; 8],
        })
    }
}
impl<const G: usize, const S: usize> SkipBlock<'_, G, S> {
    pub fn run(&mut self, pool: &[u64], _layout: &super::operands::OperandLayout) {
        self.run_partition(pool, 0, 1);
    }

    /// Partition the existing cycle, cofactor-batch and affine-mask lists.
    /// Residue accumulation and CRT reconstruction are linear, so the caller
    /// XORs these outputs with the same block weight as the unpartitioned path.
    pub fn run_partition(&mut self, pool: &[u64], part: usize, parts: usize) {
        self.accumulate_partition(pool, part, parts);
        self.reconstruct();
    }

    fn accumulate_partition(&mut self, pool: &[u64], part: usize, parts: usize) {
        let n = self.kernel.work_items();
        let work = n * part / parts..n * (part + 1) / parts;
        self.acc = [[splat(0); S]; RESIDUES];
        for half in 0..2 {
            self.accumulate(
                half,
                &|j| super::words(pool, j)[4 * half..][..4].try_into().unwrap(),
                &work,
            );
        }
    }

    /// Read one group of G sixteen-instance packs, without materializing a512-instance pool.
    pub fn run_compact(&mut self, read: impl Fn(usize) -> [u64; 4]) {
        self.accumulate_compact(read, 0, 1);
        self.reconstruct();
    }

    pub(super) fn accumulate_compact(
        &mut self,
        read: impl Fn(usize) -> [u64; 4],
        part: usize,
        parts: usize,
    ) {
        let n = self.kernel.work_items();
        let work = n * part / parts..n * (part + 1) / parts;
        self.acc = [[splat(0); S]; RESIDUES];
        self.accumulate(0, &read, &work);
    }

    pub(super) fn merge(&mut self, other: &Self) {
        for (row, other) in self.acc.iter_mut().zip(&other.acc) {
            for (out, &v) in row.iter_mut().zip(other) {
                *out = xor(*out, v);
            }
        }
    }

    fn accumulate(
        &mut self,
        half: usize,
        read: &impl Fn(usize) -> [u64; 4],
        work: &std::ops::Range<usize>,
    ) {
        let cycles = selected(&self.kernel.cycles, 0, work);
        let batches = selected(&self.kernel.batches, self.kernel.cycles.len(), work);
        let masks = selected(
            &self.kernel.masks,
            self.kernel.cycles.len() + self.kernel.batches.len(),
            work,
        );
        for cycle in cycles {
            for (bytes, indices) in self.cycle_bytes.iter_mut().zip(&cycle.sources) {
                *bytes = transpose_bytes(std::array::from_fn(|k| read(indices[k])));
            }
            macro_rules! run {
                ($n:literal, $f:literal) => {
                    run_cycle::<$n, $f, G, S>(
                        &mut self.acc,
                        (&mut self.values[..$f]).try_into().unwrap(),
                        self.cycle_bytes[..$n].try_into().unwrap(),
                        cycle.weights[..$n].try_into().unwrap(),
                        half,
                    )
                };
            }
            match cycle.sources.len() {
                1 => run!(1, 2),
                2 => run!(2, 2),
                3 => run!(3, 4),
                4 => run!(4, 4),
                5 => run!(5, 6),
                6 => run!(6, 6),
                7 => run!(7, 8),
                8 => run!(8, 8),
                _ => unreachable!("compiled short cycle"),
            }
        }
        for batch in batches {
            for (local, indices) in batch.sources.iter().enumerate() {
                self.cache[local] = transpose_bytes(std::array::from_fn(|k| read(indices[k])));
            }
            let (groups, last) = batch.groups.as_chunks::<3>();
            for groups in groups {
                run_cofactors::<6, G, S>(
                    &mut self.acc,
                    (&mut self.values[..6]).try_into().unwrap(),
                    &self.cache[..batch.sources.len()],
                    &mut self.operands[..batch.sources.len()],
                    groups,
                    half,
                );
            }
            match last.len() {
                1 => run_cofactors::<2, G, S>(
                    &mut self.acc,
                    (&mut self.values[..2]).try_into().unwrap(),
                    &self.cache[..batch.sources.len()],
                    &mut self.operands[..batch.sources.len()],
                    last,
                    half,
                ),
                2 => run_cofactors::<4, G, S>(
                    &mut self.acc,
                    (&mut self.values[..4]).try_into().unwrap(),
                    &self.cache[..batch.sources.len()],
                    &mut self.operands[..batch.sources.len()],
                    last,
                    half,
                ),
                _ => (),
            }
        }

        let mask = read(0);
        if !masks.is_empty()
            && !(0..G).all(|q| (mask[q / 4] >> (16 * (q % 4))) as u16 == u16::MAX)
            && !mask.iter().all(|&w| w == 0)
        {
            for m in 0..RESIDUES {
                let maps = [0, 1].map(|h| load(&EVAL[h][m]));
                self.values[0] = std::array::from_fn(|q| {
                    let pack = mask[q / 4] >> (16 * (q % 4));
                    let [lo, hi] = [0, 1].map(|h| {
                        map(
                            splat(((pack >> (8 * h)) & 255) * 0x0101010101010101),
                            maps[h],
                        )
                    });
                    xor(lo, hi)
                });
                for source in masks {
                    let bytes = transpose_bytes(std::array::from_fn(|k| read(source.indices[k])));
                    for (out, e) in self.values[1]
                        .iter_mut()
                        .zip(evaluate_bytes::<G>(&bytes, m))
                    {
                        *out = mul(e, source.weights[m]);
                    }
                    let acc = &mut self.acc[m];
                    extend8::<2, G>(self.values[..2].try_into().unwrap(), |i, [a, b]| {
                        acc[output_slot::<S>(half, i)] =
                            xor(acc[output_slot::<S>(half, i)], mul(a, b));
                    });
                }
            }
        }
    }

    /// The block's sums as polynomials, eight slots at a time: a slot's residues are summed over its
    /// slices into a byte per point, and the eight slots' bytes share a quadword for [`CRT`].
    #[inline(always)]
    pub(super) fn reconstruct(&mut self) {
        for g in 0..S / 8 {
            reconstruct_group(&self.acc, g, &mut self.sums[8 * g..8 * g + 8]);
        }
    }

    /// The sum at slot `i`.
    pub fn get(&self, i: usize) -> [u64; 3] {
        self.sums[i]
    }
}

// The donor CRT body for eight slots, with only its outer scheduling separated.
#[inline(always)]
fn reconstruct_group<const S: usize>(acc: &[[V; S]; RESIDUES], g: usize, out: &mut [[u64; WORDS]]) {
    let mut points = [[0u64; LANES]; RESIDUES];
    for (points, acc) in points.iter_mut().zip(acc) {
        let mut residues = splat(0);
        for (i, &x) in acc[8 * g..][..8].iter().enumerate() {
            // Byte `i`: per quadword, the XOR of its eight bytes, the slices.
            let at = splat(0xff << (8 * i));
            residues = xor(residues, map(at, map(splat(COLUMNS), x)));
        }
        *points = store(residues);
    }
    let mut bytes = [splat(0); RESIDUES];
    for (&point, maps) in points.as_flattened().iter().zip(&CRT) {
        add_mapped(&mut bytes, point, maps);
    }
    // Byte `i` of quadword `b` is byte `b` of slot `i`'s polynomial: transposed, a
    // quadword is a word of a slot's.
    let bytes = bytes.map(store);
    let bytes = bytes.as_flattened();
    let words = transpose_bytes(std::array::from_fn(|z| {
        [bytes[z], bytes[8 + z], bytes[16 + z], 0]
    }));
    for i in 0..8 {
        out[i] = std::array::from_fn(|k| words[8 * k + i]);
    }
}
