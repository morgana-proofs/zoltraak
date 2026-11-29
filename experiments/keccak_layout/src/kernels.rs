//! Donor arithmetic, adapted only where the pack/position axes have changed.

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
))]
use crate::native::along_lane;
use crate::{F128, PACKS_PER_STATE};
#[cfg(test)]
use donor::__generic::PolyEval;
use primitives::bit_fold::BitFold;
use primitives::field::{F128Unreduced, F128x8, Prod8};
use primitives::multilinear::fill_eq_table;

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
))]
#[allow(dead_code)]
#[path = "../../../src/prover/gkr/clmul.rs"]
mod clmul;

/// Donor equality kernel on only the low coordinates needed by a live prefix.
pub fn eq_prefix<'a>(point: &[F128], live: usize, scratch: &'a mut [F128]) -> &'a [F128] {
    let bits = live.max(1).next_power_of_two().ilog2() as usize;
    assert!(bits <= point.len());
    let size = 1usize << bits;
    let seed = point[bits..]
        .iter()
        .fold(F128::ONE, |a, &r| a * (F128::ONE + r));
    // SAFETY: fill_eq_table writes each element in this initialized destination.
    fill_eq_table(&point[..bits], seed, unsafe {
        primitives::as_uninit_mut(&mut scratch[..size])
    });
    &scratch[..live]
}

/// The entire instance's pack coordinates, before applying its one weight.
pub struct InstanceCoefficientFold(BitFold);
impl InstanceCoefficientFold {
    pub fn new(weights: &[F128]) -> Self {
        assert_eq!(weights.len(), 128);
        Self(BitFold::new(weights))
    }
    pub fn fold(&self, u: &[u32; 128], out: &mut [F128; 64]) {
        let mut cols = [[0u8; 64]; 16];
        for block in 0..4 {
            let p = products_view(u, block);
            for (column, words) in cols[4 * block..][..4].iter_mut().zip(p.as_chunks::<8>().0) {
                transpose_words(words, column);
            }
        }
        self.0.fold_columns(&cols, out);
    }
}

/// Donor table_maps design: compose embedding, head fold and reduction once.
pub struct NativeGroupFold(BitFold);
impl NativeGroupFold {
    pub fn new(s: F128, point: &[F128]) -> Self {
        assert_eq!(point.len(), 4);
        let mu = donor::__generic::mu_at(s);
        let eq = primitives::multilinear::eq_table(point);
        let mut weights = [F128::ZERO; 256];
        for (row, &q) in weights.as_chunks_mut::<16>().0.iter_mut().zip(&eq) {
            for (out, bits) in row
                .as_chunks_mut::<8>()
                .0
                .iter_mut()
                .zip(mu.as_chunks::<8>().0)
            {
                *out = (F128x8::splat(q) * F128x8::from_array(bits)).to_array();
            }
        }
        Self(BitFold::new(&weights))
    }
    pub fn tile(&self, rows: &[[u64; 4]; 64], out: &mut [F128; 64]) {
        let mut cols = [[0u8; 64]; 32];
        word_columns(rows, &mut cols);
        self.0.fold_columns(&cols, out);
    }
}

/// Bounded64-row byte columns, using the donor's16x16 in-register transpose.
fn word_columns(rows: &[[u64; 4]; 64], out: &mut [[u8; 64]; 32]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        use core::arch::x86_64::*;
        for block in 0..4 {
            let mut regs = std::array::from_fn::<_, 16, _>(|r| {
                primitives::load_at::<u64, __m256i>(&rows[16 * block + r], 0)
            });
            // SAFETY: this branch is compiled only with AVX2.
            unsafe {
                primitives::bits::transpose_bytes16x16_per_lane256(&mut regs);
            }
            for (byte, reg) in regs.into_iter().enumerate() {
                // SAFETY: byte columns own their sixteen-byte block.
                unsafe {
                    _mm_storeu_si128(
                        out[byte].as_mut_ptr().add(16 * block).cast(),
                        _mm256_castsi256_si128(reg),
                    );
                    _mm_storeu_si128(
                        out[16 + byte].as_mut_ptr().add(16 * block).cast(),
                        _mm256_extracti128_si256::<1>(reg),
                    );
                }
            }
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    for (r, row) in rows.iter().enumerate() {
        for byte in 0..32 {
            out[byte][r] = (row[byte / 8] >> (8 * (byte % 8))) as u8;
        }
    }
}

/// Donor register/tile transpose, borrowing native words without a byte copy.
#[inline]
pub fn transpose_words(words: &[u64; 8], out: &mut [u8; 64]) {
    #[cfg(target_endian = "little")]
    let bytes = primitives::cast_slice::<u64, u8>(words).try_into().unwrap();
    #[cfg(target_endian = "big")]
    let storage: [u8; 64] = std::array::from_fn(|i| words[i / 8].to_le_bytes()[i % 8]);
    #[cfg(target_endian = "big")]
    let bytes = &storage;
    primitives::bits::bit_transpose_64bytes(bytes, out);
}

/// Bounded input tile for the donor's residue skip, eight256-bit groups.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
))]
pub struct NativeMixed {
    kernel: Box<donor::__generic::NativeSkip>,
    a: [[u64; 4]; 8],
    b: [[u64; 4]; 8],
    weights: [[u64; 2]; 8],
    live: usize,
}
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
))]
impl Default for NativeMixed {
    fn default() -> Self {
        Self::new()
    }
}
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
))]
impl NativeMixed {
    pub fn new() -> Self {
        Self {
            kernel: donor::__generic::NativeSkip::__native(),
            a: [[0; 4]; 8],
            b: [[0; 4]; 8],
            weights: [[0; 2]; 8],
            live: 0,
        }
    }
    pub fn bytes(&self) -> usize {
        size_of_val(self.kernel.as_ref()) + size_of::<Self>()
    }
    pub fn clear(&mut self) {
        self.kernel.__native_clear();
        self.live = 0;
    }
    pub fn add(&mut self, state: &crate::State, group: usize, weight: [u64; 2]) {
        for k in 0..4 {
            let lane = 4 * group + k;
            self.a[self.live][k] = if lane < 25 {
                state[crate::native::along_lane(lane, 1)]
            } else {
                0
            };
            self.b[self.live][k] = if lane < 25 {
                state[crate::native::along_lane(lane, 2)]
            } else {
                0
            };
        }
        self.weights[self.live] = weight;
        self.live += 1;
        if self.live == 8 {
            self.flush();
        }
    }
    fn flush(&mut self) {
        self.kernel.__native_add(&self.a, &self.b, &self.weights);
        self.live = 0;
    }
    pub fn finish(&mut self) -> [[u64; 3]; 65] {
        if self.live != 0 {
            self.weights[self.live..].fill([0; 2]);
            self.flush();
        }
        self.kernel.__native_finish()
    }
}

/// The donor raw-product loop, loading chi operands through native-lane views.
pub fn products_view(u: &[u32; PACKS_PER_STATE], block: usize) -> [u64; 32] {
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "pclmulqdq"
    ))]
    {
        use clmul::{V, Vector};
        if V::N <= 2 {
            let mut out = [0u64; 32];
            let ones = V::splat(donor::rmfe::RMFE.ones as u64);
            for lane in 8 * block..(8 * block + 8).min(25) {
                for q in (0..4).step_by(2 * V::N) {
                    // SAFETY: these views hold four packs per real lane, and
                    // 2*N<=4. Every store stays in this block's32 products.
                    unsafe {
                        let (a, b, c) = (
                            V::load_packs(u.as_ptr().add(4 * lane + q)),
                            V::load_packs(u.as_ptr().add(4 * along_lane(lane, 1) + q)),
                            V::load_packs(u.as_ptr().add(4 * along_lane(lane, 2) + q)),
                        );
                        let linear = a.xor(c);
                        let even = b.clmul::<0x00>(c).xor(linear.clmul::<0x00>(ones));
                        let odd = b.clmul::<0x11>(c).xor(linear.clmul::<0x11>(ones));
                        V::store(out.as_mut_ptr().add(4 * (lane % 8) + q), even.unpacklo(odd));
                    }
                }
            }
            return out;
        }
    }
    let [a, b, c] = crate::native::block_views(u, block);
    donor::kernels::products(&a, &b, &c)
}

/// Donor kernels.rs::extend_group, with seven zero slots for safe vector tails.
#[inline]
pub fn extend_group(v: &[u32; 16]) -> [u32; 72] {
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
    let mut out = [0u32; 72];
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

pub fn mixed_points() -> [usize; 65] {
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
    const LOW: [(usize, usize); 4] = [(2, 0), (2, 1), (0, 2), (1, 2)];
    let index = |a: (usize, usize), b: (usize, usize)| a.0 + 3 * a.1 + 9 * b.0 + 27 * b.1;
    std::array::from_fn(|i| match i {
        0..20 => index(((i % 4) & 1, (i % 4) >> 1), HIGH[4 + i / 4]),
        20..56 => index(LOW[(i - 20) % 4], HIGH[(i - 20) / 4]),
        _ => index((2, 2), HIGH[i - 56]),
    })
}

#[inline]
pub fn ternary(i: usize) -> usize {
    (0..4).map(|b| ((i >> b) & 1) * 3usize.pow(b)).sum()
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
))]
mod accum {
    use super::clmul::{V, Vector};
    const WIDTH: usize = 2 * V::N;
    pub struct WeightedPolys {
        // Even/odd packs, separately multiplied by the weight's two words.
        values: Vec<[V; 4]>,
    }
    impl Default for WeightedPolys {
        fn default() -> Self {
            Self {
                values: vec![[V::zero(); 4]; 81usize.div_ceil(WIDTH)],
            }
        }
    }
    impl WeightedPolys {
        pub fn bytes(&self) -> usize {
            size_of_val(self.values.as_slice())
        }
        pub fn clear(&mut self) {
            self.values.fill([V::zero(); 4]);
        }
        pub fn add_raw(&mut self, at: usize, products: &[u64], weight: [u64; 2]) {
            assert!(at.is_multiple_of(WIDTH) && products.len().is_multiple_of(WIDTH));
            let (w0, w1) = (V::splat(weight[0]), V::splat(weight[1]));
            for (k, p) in products.as_chunks::<WIDTH>().0.iter().enumerate() {
                // SAFETY: p has2*N readable words.
                let p = unsafe { V::load(p.as_ptr()) };
                let terms = [
                    p.clmul::<0x00>(w0),
                    p.clmul::<0x00>(w1),
                    p.clmul::<0x11>(w0),
                    p.clmul::<0x11>(w1),
                ];
                for (acc, term) in self.values[at / WIDTH + k].iter_mut().zip(terms) {
                    *acc = acc.xor(term);
                }
            }
        }
        pub fn add_mixed(&mut self, a: &[u32; 72], b: &[u32; 72], weight: [u64; 2]) {
            let (w0, w1) = (V::splat(weight[0]), V::splat(weight[1]));
            for k in 0..65usize.div_ceil(WIDTH) {
                // SAFETY: both arrays include initialized vector-tail zeros.
                let (a, b) = unsafe {
                    (
                        V::load_packs(a.as_ptr().add(k * WIDTH)),
                        V::load_packs(b.as_ptr().add(k * WIDTH)),
                    )
                };
                let (even, odd) = (a.clmul::<0x00>(b), a.clmul::<0x11>(b));
                let terms = [
                    even.clmul::<0x00>(w0),
                    even.clmul::<0x00>(w1),
                    odd.clmul::<0x00>(w0),
                    odd.clmul::<0x00>(w1),
                ];
                for (acc, term) in self.values[16 / WIDTH + k].iter_mut().zip(terms) {
                    *acc = acc.xor(term);
                }
            }
        }
        pub fn polynomials(&self) -> [[u64; 3]; 81] {
            let mut out = [[0u64; 3]; 81];
            for (g, values) in self.values.iter().enumerate() {
                let mut words = [[0u64; 2 * V::N]; 4];
                for (out, &v) in words.iter_mut().zip(values) {
                    // SAFETY: each output holds2*N writable words.
                    unsafe {
                        V::store(out.as_mut_ptr(), v);
                    }
                }
                for lane in 0..V::N {
                    for parity in 0..2 {
                        let i = g * WIDTH + 2 * lane + parity;
                        if i < 81 {
                            let lo = &words[2 * parity];
                            let hi = &words[2 * parity + 1];
                            out[i] = [
                                lo[2 * lane],
                                lo[2 * lane + 1] ^ hi[2 * lane],
                                hi[2 * lane + 1],
                            ];
                        }
                    }
                }
            }
            out
        }
    }
}

#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
)))]
mod accum {
    use primitives::field::gf2_64::mul_wide;
    pub struct WeightedPolys {
        values: [[u64; 3]; 81],
    }
    impl Default for WeightedPolys {
        fn default() -> Self {
            Self {
                values: [[0; 3]; 81],
            }
        }
    }
    impl WeightedPolys {
        pub fn bytes(&self) -> usize {
            size_of_val(&self.values)
        }
        pub fn clear(&mut self) {
            self.values.fill([0; 3]);
        }
        pub fn add_raw(&mut self, at: usize, products: &[u64], weight: [u64; 2]) {
            for (acc, &p) in self.values[at..].iter_mut().zip(products) {
                let a = mul_wide(weight[0], p);
                let b = mul_wide(weight[1], p);
                acc[0] ^= a as u64;
                acc[1] ^= (a >> 64) as u64 ^ b as u64;
                acc[2] ^= (b >> 64) as u64;
            }
        }
        pub fn add_mixed(&mut self, a: &[u32; 72], b: &[u32; 72], w: [u64; 2]) {
            let p = std::array::from_fn::<_, 65, _>(|i| mul_wide(a[i] as u64, b[i] as u64) as u64);
            self.add_raw(16, &p, w);
        }
        pub fn polynomials(&self) -> [[u64; 3]; 81] {
            self.values
        }
    }
}
pub use accum::WeightedPolys;

/// Normalized quadratic round: chi at zero and its quadratic coefficient.
pub fn tail_round(tables: [&[F128]; 3], weights: &[F128], kappa: F128) -> (F128, F128) {
    let pairs = weights.len();
    let (mut zero, mut infinity) = (Prod8::ZERO, Prod8::ZERO);
    let full = pairs / 8;
    for group in 0..full {
        let read = |a: &[F128]| {
            F128x8::even_odd(
                F128x8::from_array(a[16 * group..][..8].try_into().unwrap()),
                F128x8::from_array(a[16 * group + 8..][..8].try_into().unwrap()),
            )
        };
        let ((x0, _), (y0, y1), (z0, z1)) = (read(tables[0]), read(tables[1]), read(tables[2]));
        let w = F128x8::from_array(weights[8 * group..][..8].try_into().unwrap());
        let q0 = y0 * z0 + F128x8::splat(kappa) * (x0 + z0);
        let q2 = (y0 + y1) * (z0 + z1);
        zero ^= w.mul_unreduced(q0);
        infinity ^= w.mul_unreduced(q2);
    }
    let (mut a, mut b) = (F128Unreduced::ZERO, F128Unreduced::ZERO);
    for (j, &w) in weights.iter().enumerate().skip(8 * full) {
        let (x, y, z) = (tables[0], tables[1], tables[2]);
        a ^= w.mul_unreduced(y[2 * j] * z[2 * j] + kappa * (x[2 * j] + z[2 * j]));
        b ^= w.mul_unreduced((y[2 * j] + y[2 * j + 1]) * (z[2 * j] + z[2 * j + 1]));
    }
    (zero.reduce() + a.reduce(), infinity.reduce() + b.reduce())
}

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::field::gf2_64::mul_wide;
    #[test]
    fn native_group_map_matches_dense_embedding_and_byte_columns() {
        let s = F128::new(0x123456789abcdef, 0xfedcba987654321);
        let lookup = PolyEval::new(s, 24);
        let point = [F128::new(13, 7); 4];
        let map = NativeGroupFold::new(s, &point);
        let eq = primitives::multilinear::eq_table(&point);
        let mut rng = 0x987654321abcdefu64;
        let rows = std::array::from_fn::<_, 64, _>(|_| {
            std::array::from_fn(|_| {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                rng
            })
        });
        let mut cols = [[0u8; 64]; 32];
        word_columns(&rows, &mut cols);
        for byte in 0..32 {
            for row in 0..64 {
                assert_eq!(
                    cols[byte][row],
                    (rows[row][byte / 8] >> (8 * (byte % 8))) as u8
                );
            }
        }
        let mut values = [F128::ZERO; 64];
        map.tile(&rows, &mut values);
        for i in 0..64 {
            let want = (0..16)
                .map(|q| {
                    let bits = (rows[i][q / 4] >> (16 * (q % 4))) as u16;
                    eq[q] * lookup.eval(&[donor::rmfe::RMFE.embed(bits) as u64, 0, 0])
                })
                .sum::<F128>();
            assert_eq!(values[i], want);
        }
    }
    #[test]
    fn native_polynomial_and_weighted_kernels_match_scalar_equations() {
        let (inputs, _) = crate::fixtures(3, 123);
        let cache = crate::native::Cache::generate(&inputs);
        let s = F128::new(0x123456789abcdef, 0xabcdef23456789);
        let basis = donor::__generic::PowerBasis::new(s).unwrap();
        let eval = PolyEval::new(s, 24);
        let mut acc = WeightedPolys::default();
        let mut want = [F128::ZERO; 81];
        for r in [0, 7, 23] {
            for (i, state) in cache.round(r).iter().enumerate() {
                let mut u = [0u32; 128];
                crate::native::expand(state, &mut u);
                for block in 0..4 {
                    let views = crate::native::block_views(&u, block);
                    let raw = products_view(&u, block);
                    assert_eq!(
                        raw,
                        donor::kernels::products_portable(&views[0], &views[1], &views[2])
                    );
                    for half in 0..2 {
                        let w = F128::new((7 * r + 13 * i + block + half) as u64 + 1, 0x98765);
                        acc.add_raw(0, &raw[16 * half..][..16], basis.to_poly(w));
                        for k in 0..16 {
                            want[k] += w * eval.eval(&[raw[16 * half + k], 0, 0]);
                        }
                        let a = extend_group(views[1][16 * half..][..16].try_into().unwrap());
                        let b = extend_group(views[2][16 * half..][..16].try_into().unwrap());
                        acc.add_mixed(&a, &b, basis.to_poly(w));
                        for k in 0..65 {
                            want[16 + k] +=
                                w * eval.eval(&[mul_wide(a[k] as u64, b[k] as u64) as u64, 0, 0]);
                        }
                    }
                }
            }
        }
        let raw = acc.polynomials();
        assert_eq!(
            std::array::from_fn::<_, 81, _>(|i| eval.eval(&raw[i][..3])),
            want
        );
    }

    #[test]
    fn coefficient_fold_and_prefix_equality_match_dense_definitions() {
        let point = (0..12)
            .map(|i| F128::new(i * 37 + 17, i + 7))
            .collect::<Vec<_>>();
        let low = primitives::multilinear::eq_table(&point[..7]);
        let fold = InstanceCoefficientFold::new(&low);
        let u = std::array::from_fn(|i| {
            if i < 100 {
                donor::rmfe::RMFE.embed((i as u16).wrapping_mul(19713))
            } else {
                0
            }
        });
        let mut products = [0u64; 128];
        for block in 0..4 {
            let v = crate::native::block_views(&u, block);
            products[32 * block..][..32]
                .copy_from_slice(&donor::kernels::products_portable(&v[0], &v[1], &v[2]));
        }
        let mut got = [F128::ZERO; 64];
        fold.fold(&u, &mut got);
        for (j, &got) in got.iter().enumerate() {
            let want = products
                .iter()
                .zip(&low)
                .filter(|(p, _)| *p >> j & 1 != 0)
                .map(|(_, &w)| w)
                .sum::<F128>();
            assert_eq!(got, want);
        }
        let full = primitives::multilinear::eq_table(&point);
        let mut scratch = vec![F128::ZERO; 4096];
        for n in [1, 3, 7, 16, 65, 129, 1025, 4096] {
            assert_eq!(eq_prefix(&point, n, &mut scratch), &full[..n]);
        }
    }
}
