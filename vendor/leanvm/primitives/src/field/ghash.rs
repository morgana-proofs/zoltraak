//! GHASH-basis challenge arithmetic, backed by upstream Flock.
//! c0/c1 are raw low/high polynomial limbs; K coefficients have explicit APIs.
use super::gf2_64::F64;
use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul, MulAssign};
use flock_field::{F128 as A, F256Unreduced};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct F128 {
    pub c0: u64,
    pub c1: u64,
}
impl F128 {
    pub const ZERO: Self = Self::new(0, 0);
    pub const ONE: Self = Self::new(1, 0);
    pub const Y: Self = Self::new(2, 0);
    pub const fn new(c0: u64, c1: u64) -> Self {
        Self { c0, c1 }
    }
    pub const fn to_limbs(self) -> [u64; 2] {
        [self.c0, self.c1]
    }
    pub const fn from_limbs(v: [u64; 2]) -> Self {
        Self::new(v[0], v[1])
    }
    pub const fn is_zero(self) -> bool {
        self.c0 == 0 && self.c1 == 0
    }
    fn a(self) -> A {
        A::new(self.c0, self.c1)
    }
    fn from_a(v: A) -> Self {
        Self::new(v.lo, v.hi)
    }
    pub fn from_coeffs(a: F64, b: F64) -> Self {
        Self::from_a(verifier::field_a::from_coeffs(a.0, b.0))
    }
    pub fn to_coeffs(self) -> [F64; 2] {
        verifier::field_a::coeffs(self.a()).map(F64)
    }
    pub fn as_base(self) -> Option<F64> {
        let [a, b] = self.to_coeffs();
        b.is_zero().then_some(a)
    }
    pub fn square(self) -> Self {
        Self::from_a(self.a().square())
    }
    pub fn inv(self) -> Self {
        Self::from_a(self.a().inv())
    }
    pub fn frobenius(self) -> Self {
        let mut a = self;
        for _ in 0..64 {
            a = a.square();
        }
        a
    }
    pub fn mul_unreduced(self, rhs: Self) -> F128Unreduced {
        F128Unreduced(self.a().mul_unreduced(rhs.a()))
    }
    pub fn mul_base(self, k: F64) -> Self {
        self * Self::from(k)
    }
    pub fn mul_base_unreduced(self, k: F64) -> F128Unreduced {
        self.mul_unreduced(Self::from(k))
    }
}
impl Add for F128 {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self::new(self.c0 ^ rhs.c0, self.c1 ^ rhs.c1)
    }
}
impl AddAssign for F128 {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}
impl Mul for F128 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self::from_a(self.a() * rhs.a())
    }
}
impl MulAssign for F128 {
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}
impl From<F64> for F128 {
    fn from(v: F64) -> Self {
        Self::from_a(verifier::field_a::embed(v.0))
    }
}
impl From<u128> for F128 {
    fn from(v: u128) -> Self {
        Self::new(v as u64, (v >> 64) as u64)
    }
}
impl From<F128> for u128 {
    fn from(v: F128) -> Self {
        u128::from(v.c0) | (u128::from(v.c1) << 64)
    }
}
impl Sum for F128 {
    fn sum<I: Iterator<Item = Self>>(v: I) -> Self {
        v.fold(Self::ZERO, |a, b| a + b)
    }
}
impl<'a> Sum<&'a F128> for F128 {
    fn sum<I: Iterator<Item = &'a F128>>(v: I) -> Self {
        v.copied().sum()
    }
}
impl Product for F128 {
    fn product<I: Iterator<Item = Self>>(v: I) -> Self {
        v.fold(Self::ONE, |a, b| a * b)
    }
}
impl<'a> Product<&'a F128> for F128 {
    fn product<I: Iterator<Item = &'a F128>>(v: I) -> Self {
        v.copied().product()
    }
}
/// Two products using Flock's paired PMULL kernel where available.
#[inline]
pub fn mul2(a: [F128; 2], b: [F128; 2]) -> [F128; 2] {
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    {
        // SAFETY: aes (PMULL) is enabled for this target.
        return unsafe {
            flock_field::gf2_128::aarch64::ghash_mul_vec2_neon(a.map(F128::a), b.map(F128::a))
        }
        .map(F128::from_a);
    }
    #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
    std::array::from_fn(|i| a[i] * b[i])
}

/// Four products using Flock's GHASH vector arithmetic, not B's basis kernels.
#[inline]
pub fn mul4(a: [F128; 4], b: [F128; 4]) -> [F128; 4] {
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq"
    ))]
    {
        // SAFETY: target features are cfg-gated; each array holds four readable elements.
        return unsafe { bulk_x86::mul4(a, b) };
    }
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq"
    )))]
    {
        let lo = mul2([a[0], a[1]], [b[0], b[1]]);
        let hi = mul2([a[2], a[3]], [b[2], b[3]]);
        [lo[0], lo[1], hi[0], hi[1]]
    }
}

pub fn mul_unreduced4(a: [F128; 4], b: [F128; 4]) -> [F128Unreduced; 4] {
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq"
    ))]
    // SAFETY: target features are cfg-gated and each array holds four values.
    return unsafe { bulk_x86::mul_unreduced4(a, b) };
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq"
    )))]
    std::array::from_fn(|i| a[i].mul_unreduced(b[i]))
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct F128Unreduced(F256Unreduced);
impl F128Unreduced {
    pub const ZERO: Self = Self(F256Unreduced::ZERO);
    pub fn reduce(self) -> F128 {
        F128::from_a(self.0.reduce())
    }
}
impl From<F128> for F128Unreduced {
    fn from(v: F128) -> Self {
        Self(F256Unreduced {
            r0: v.c0,
            r1: v.c1,
            r2: 0,
            r3: 0,
        })
    }
}
impl BitXor for F128Unreduced {
    type Output = Self;
    fn bitxor(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}
impl BitXorAssign for F128Unreduced {
    fn bitxor_assign(&mut self, rhs: Self) {
        self.0 ^= rhs.0;
    }
}

#[derive(Clone, Copy, Debug, Default)]
#[repr(C, align(64))]
pub struct Weights8 {
    lo: [u64; 8],
    hi: [u64; 8],
}
unsafe impl crate::Plain for Weights8 {}
impl Weights8 {
    pub fn new(w: &[F128; 8]) -> Self {
        let mut out = Self::default();
        for j in 0..4 {
            let (e, o) = (w[2 * j], w[2 * j + 1]);
            out.lo[2 * j..2 * j + 2].copy_from_slice(&e.to_limbs());
            out.hi[2 * j..2 * j + 2].copy_from_slice(&o.to_limbs());
        }
        out
    }
    pub fn get(&self, i: usize) -> F128 {
        let j = i / 2;
        let p = if i % 2 == 0 { &self.lo } else { &self.hi };
        F128::new(p[2 * j], p[2 * j + 1])
    }
}
pub fn dot_base(w: &[Weights8], k: &[F64]) -> F128Unreduced {
    assert_eq!(k.len(), 8 * w.len());
    w.iter()
        .zip(k.as_chunks::<8>().0)
        .fold(F128Unreduced::ZERO, |sum, (w, k)| {
            let weights: [F128; 8] = std::array::from_fn(|i| w.get(i));
            let values = k.map(F128::from);
            sum ^ dot_unreduced(&weights, &values)
        })
}

/// A repeated mixed dot product with fixed A-valued weights. Resolve their
/// two K coordinates once; keep the large K-valued input in its original
/// representation. Only the final two sums are embedded into A.
pub struct BaseDot(Vec<[u64; 2]>);

impl BaseDot {
    /// Evaluate four independent K-valued inputs against the same A weights.
    /// SIMD lanes follow instances, retaining both K coordinates throughout.
    #[inline]
    pub fn eval_coefficients4_by(&self, value: impl Fn(usize) -> [F64; 4]) -> [[F64; 2]; 4] {
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "vpclmulqdq"
        ))]
        // SAFETY: the compile-time gates supply every vector instruction;
        // callbacks provide exactly four initialized K words per coefficient.
        return unsafe { bulk_x86::base_dot4_by(&self.0, value) };
        #[cfg(not(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "vpclmulqdq"
        )))]
        {
            let mut sums = [[0u128; 2]; 4];
            for (i, weights) in self.0.iter().enumerate() {
                let values = value(i);
                for lane in 0..4 {
                    for j in 0..2 {
                        sums[lane][j] ^= super::gf2_64::mul_wide(weights[j], values[lane].0);
                    }
                }
            }
            sums.map(|v| v.map(|v| F64(super::gf2_64::reduce(v))))
        }
    }
    pub fn new(weights: &[F128]) -> Self {
        Self(weights.iter().map(|w| w.to_coeffs().map(|k| k.0)).collect())
    }

    pub fn eval(&self, values: &[F64]) -> F128 {
        let [a, b] = self.eval_coefficients(values);
        F128::from_coeffs(a, b)
    }

    /// Keep the two K coordinates so a caller can embed many dot results in
    /// one native basis-map application instead of scalar per-result lookups.
    pub fn eval_coefficients(&self, values: &[F64]) -> [F64; 2] {
        assert_eq!(self.0.len(), values.len());
        if values.is_empty() {
            return [F64::ZERO; 2];
        }
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "vpclmulqdq"
        ))]
        // SAFETY: the kernel's instruction set is enabled at compile time.
        let sums = unsafe { bulk_x86::base_dot(&self.0, values) };
        #[cfg(not(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "vpclmulqdq"
        )))]
        let sums = self
            .0
            .iter()
            .zip(values)
            .fold([0u128; 2], |mut sum, (w, k)| {
                for j in 0..2 {
                    sum[j] ^= super::gf2_64::mul_wide(w[j], k.0);
                }
                sum
            });
        sums.map(|v| F64(super::gf2_64::reduce(v)))
    }
    /// Mixed dot over a sparse or computed K source, without a temporary gather.
    pub fn eval_coefficients_by(&self, value: impl Fn(usize) -> F64) -> [F64; 2] {
        if self.0.is_empty() {
            return [F64::ZERO; 2];
        }
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "vpclmulqdq"
        ))]
        // SAFETY: the cfg gate supplies all vector instructions. The callback
        // is safe and is invoked only for indices inside this weight table.
        let sums = unsafe { bulk_x86::base_dot_by(&self.0, &value) };
        #[cfg(not(all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "vpclmulqdq"
        )))]
        let sums = self
            .0
            .iter()
            .enumerate()
            .fold([0u128; 2], |mut sum, (i, w)| {
                let k = value(i).0;
                for j in 0..2 {
                    sum[j] ^= super::gf2_64::mul_wide(w[j], k);
                }
                sum
            });
        sums.map(|v| F64(super::gf2_64::reduce(v)))
    }
}

/// Apply the common K embedding to a contiguous batch with the native
/// bit-fold kernel. The basis map is prepared once, independently of the
/// witness and challenges; no per-word lookup through eight field tables.
pub fn embed_slice(values: &[F64], out: &mut [F128]) {
    assert_eq!(values.len(), out.len());
    static MAP: std::sync::OnceLock<crate::bit_fold::BitFold> = std::sync::OnceLock::new();
    let map = MAP.get_or_init(|| {
        crate::bit_fold::BitFold::new(&std::array::from_fn::<_, 64, _>(|b| {
            F128::from(F64(1 << b))
        }))
    });
    #[cfg(target_endian = "little")]
    let rows: &[[u8; 8]] = crate::cast_slice(values);
    #[cfg(target_endian = "big")]
    let bytes = values.iter().map(|v| v.0.to_le_bytes()).collect::<Vec<_>>();
    #[cfg(target_endian = "big")]
    let rows = bytes.as_slice();
    let mut buffer = [F128::ZERO; 64];
    for (rows, out) in rows.chunks(64).zip(out.chunks_mut(64)) {
        map.fold_block(rows, &mut buffer);
        out.copy_from_slice(&buffer[..rows.len()]);
    }
}

/// Batched A -> quadratic K-coordinate basis map. This is a binary linear
/// map, so it uses the same native bit fold as Boolean witness contractions.
pub fn coefficient_slice(values: &[F128], out: &mut [F64]) {
    assert_eq!(out.len(), 2 * values.len());
    static MAP: std::sync::OnceLock<crate::bit_fold::BitFold> = std::sync::OnceLock::new();
    let map = MAP.get_or_init(|| {
        crate::bit_fold::BitFold::new(&std::array::from_fn::<_, 128, _>(|b| {
            let v = if b < 64 {
                F128::new(1 << b, 0)
            } else {
                F128::new(0, 1 << (b - 64))
            };
            let [a, b] = v.to_coeffs();
            F128::new(a.0, b.0)
        }))
    });
    #[cfg(target_endian = "little")]
    let rows: &[[u8; 16]] = crate::cast_slice(values);
    #[cfg(target_endian = "big")]
    let bytes = values
        .iter()
        .map(|v| {
            let mut b = [0; 16];
            b[..8].copy_from_slice(&v.c0.to_le_bytes());
            b[8..].copy_from_slice(&v.c1.to_le_bytes());
            b
        })
        .collect::<Vec<_>>();
    #[cfg(target_endian = "big")]
    let rows = bytes.as_slice();
    let mut buffer = [F128::ZERO; 64];
    for (rows, out) in rows.chunks(64).zip(out.chunks_mut(128)) {
        map.fold_block(rows, &mut buffer);
        for (v, w) in buffer.iter().zip(out.chunks_exact_mut(2)) {
            w[0] = F64(v.c0);
            w[1] = F64(v.c1);
        }
    }
}

/// Inverse of coefficient_slice, with the identical shared K embedding.
pub fn from_coefficient_slice(values: &[F64], out: &mut [F128]) {
    assert_eq!(values.len(), 2 * out.len());
    static MAP: std::sync::OnceLock<crate::bit_fold::BitFold> = std::sync::OnceLock::new();
    let map = MAP.get_or_init(|| {
        crate::bit_fold::BitFold::new(&std::array::from_fn::<_, 128, _>(|b| {
            if b < 64 {
                F128::from_coeffs(F64(1 << b), F64::ZERO)
            } else {
                F128::from_coeffs(F64::ZERO, F64(1 << (b - 64)))
            }
        }))
    });
    #[cfg(target_endian = "little")]
    let rows: &[[u8; 16]] = crate::cast_slice(values);
    #[cfg(target_endian = "big")]
    let bytes = values
        .chunks_exact(2)
        .map(|v| {
            let mut b = [0; 16];
            b[..8].copy_from_slice(&v[0].0.to_le_bytes());
            b[8..].copy_from_slice(&v[1].0.to_le_bytes());
            b
        })
        .collect::<Vec<_>>();
    #[cfg(target_endian = "big")]
    let rows = bytes.as_slice();
    let mut buffer = [F128::ZERO; 64];
    for (rows, out) in rows.chunks(64).zip(out.chunks_mut(64)) {
        map.fold_block(rows, &mut buffer);
        out.copy_from_slice(&buffer[..rows.len()]);
    }
}

// The views below change Rust types only: both use identical GHASH limbs.
const _: () = {
    assert!(core::mem::size_of::<F128>() == core::mem::size_of::<A>());
    assert!(core::mem::align_of::<F128>() <= core::mem::align_of::<A>());
    assert!(core::mem::offset_of!(F128, c0) == core::mem::offset_of!(A, lo));
    assert!(core::mem::offset_of!(F128, c1) == core::mem::offset_of!(A, hi));
};

#[cfg(any(
    all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq"
    ),
    all(target_arch = "aarch64", target_feature = "aes")
))]
#[inline]
fn flock_slice(values: &[F128]) -> &[A] {
    assert!(values.as_ptr().cast::<A>().is_aligned());
    // SAFETY: checked alignment, equal size, field offsets and representation above;
    // every limb pattern is valid, and the view retains the shared borrow.
    unsafe { core::slice::from_raw_parts(values.as_ptr().cast(), values.len()) }
}
#[cfg(any(
    all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq"
    ),
    all(target_arch = "aarch64", target_feature = "aes")
))]
#[inline]
fn flock_slice_mut(values: &mut [F128]) -> &mut [A] {
    assert!(values.as_ptr().cast::<A>().is_aligned());
    // SAFETY: checked alignment, same layout proof as flock_slice; retain the exclusive borrow.
    unsafe { core::slice::from_raw_parts_mut(values.as_mut_ptr().cast(), values.len()) }
}

/// Fold adjacent pairs using Flock's architecture-selected slice kernel.
#[inline]
pub fn fold_adjacent(out: &mut [F128], values: &[F128], r: F128) {
    assert_eq!(values.len(), 2 * out.len());
    #[cfg(any(
        all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "vpclmulqdq"
        ),
        all(target_arch = "aarch64", target_feature = "aes")
    ))]
    if values.as_ptr().cast::<A>().is_aligned() && out.as_ptr().cast::<A>().is_aligned() {
        // Vec-backed hot paths are 16-byte aligned. Keep the original 8-byte
        // ABI required by the K NTT, checking alignment before forming A views.
        flock_field::f128_slice::fold_pairs(flock_slice(values), 0, flock_slice_mut(out), r.a());
        return;
    }
    for (out, pair) in out.iter_mut().zip(values.as_chunks::<2>().0) {
        *out = pair[0] + r * (pair[0] + pair[1]);
    }
}

/// Exact unreduced dot product, accumulating in Flock's native wide registers.
#[inline]
pub fn dot_unreduced(a: &[F128], b: &[F128]) -> F128Unreduced {
    assert_eq!(a.len(), b.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq",
        target_feature = "sse4.1"
    ))]
    {
        // SAFETY: cfg gates the Flock accumulator's target features.
        return unsafe { bulk_x86::dot(a, b) };
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    {
        use flock_field::gf2_128::aarch64::{WideNeon, wide_mul_unreduced_neon};
        // SAFETY: aarch64/aes guarantees NEON and PMULL.
        return unsafe {
            let mut acc = WideNeon::zero();
            for (&a, &b) in a.iter().zip(b) {
                acc.xor_assign(wide_mul_unreduced_neon(a.a(), b.a()));
            }
            F128Unreduced(acc.to_unreduced())
        };
    }
    #[cfg(not(any(
        all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "vpclmulqdq",
            target_feature = "sse4.1"
        ),
        all(target_arch = "aarch64", target_feature = "aes")
    )))]
    a.iter().zip(b).fold(F128Unreduced::ZERO, |sum, (&a, &b)| {
        sum ^ a.mul_unreduced(b)
    })
}

/// The two adjacent-pair sumcheck coefficients, retaining deferred reduction.
#[inline]
pub fn adjacent_dots(a: &[F128], b: &[F128]) -> (F128Unreduced, F128Unreduced) {
    assert_eq!(a.len(), b.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq",
        target_feature = "sse4.1"
    ))]
    {
        // SAFETY: cfg gates the Flock accumulator and lane-permute features.
        return unsafe { bulk_x86::adjacent_dots(a, b) };
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    {
        use flock_field::gf2_128::aarch64::{WideNeon, wide_mul_unreduced_neon};
        // SAFETY: aarch64/aes guarantees NEON and PMULL.
        return unsafe {
            let (mut zero, mut infinity) = (WideNeon::zero(), WideNeon::zero());
            for (a, b) in a.as_chunks::<2>().0.iter().zip(b.as_chunks::<2>().0) {
                zero.xor_assign(wide_mul_unreduced_neon(a[0].a(), b[0].a()));
                infinity.xor_assign(wide_mul_unreduced_neon(
                    (a[0] + a[1]).a(),
                    (b[0] + b[1]).a(),
                ));
            }
            (
                F128Unreduced(zero.to_unreduced()),
                F128Unreduced(infinity.to_unreduced()),
            )
        };
    }
    #[cfg(not(any(
        all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "vpclmulqdq",
            target_feature = "sse4.1"
        ),
        all(target_arch = "aarch64", target_feature = "aes")
    )))]
    {
        let (mut zero, mut infinity) = (F128Unreduced::ZERO, F128Unreduced::ZERO);
        for (a, b) in a.as_chunks::<2>().0.iter().zip(b.as_chunks::<2>().0) {
            zero ^= a[0].mul_unreduced(b[0]);
            infinity ^= (a[0] + a[1]).mul_unreduced(b[0] + b[1]);
        }
        (zero, infinity)
    }
}

/// Dot coefficients for adjacent rows of `width` entries. Keep the two
/// native accumulators live across all rows, not one reduction per bit plane.
pub fn row_pair_dots(a: &[F128], b: &[F128], width: usize) -> (F128, F128) {
    assert_eq!(a.len(), b.len());
    assert!(width > 0 && a.len().is_multiple_of(2 * width));
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq",
        target_feature = "sse4.1"
    ))]
    if width.is_multiple_of(4) {
        // SAFETY: cfg carries the kernel's instruction set; complete rows
        // and four-element chunks were checked above.
        return unsafe { bulk_x86::row_pair_dots(a, b, width) };
    }
    let (mut zero, mut infinity) = (F128Unreduced::ZERO, F128Unreduced::ZERO);
    for (a, b) in a.chunks_exact(2 * width).zip(b.chunks_exact(2 * width)) {
        for j in 0..width {
            zero ^= a[j].mul_unreduced(b[j]);
            infinity ^= (a[j] + a[width + j]).mul_unreduced(b[j] + b[width + j]);
        }
    }
    (zero.reduce(), infinity.reduce())
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "vpclmulqdq"
))]
mod bulk_x86 {
    use super::*;
    use core::arch::x86_64::*;
    use flock_field::gf2_128::x86_64::{WideGhashX4, ghash_mul_x4};

    #[inline]
    pub(super) unsafe fn base_dot4_by(
        weights: &[[u64; 2]],
        value: impl Fn(usize) -> [F64; 4],
    ) -> [[F64; 2]; 4] {
        unsafe {
            let repeat = _mm512_set_epi64(3, 3, 2, 2, 1, 1, 0, 0);
            let (mut a, mut b) = (_mm512_setzero_si512(), _mm512_setzero_si512());
            for (i, weights) in weights.iter().enumerate() {
                let weights = _mm512_broadcast_i64x2(_mm_loadu_si128(weights.as_ptr().cast()));
                let values = value(i);
                let values = _mm512_permutexvar_epi64(
                    repeat,
                    _mm512_castsi256_si512(_mm256_loadu_si256(values.as_ptr().cast())),
                );
                a = _mm512_xor_si512(a, _mm512_clmulepi64_epi128::<0x00>(weights, values));
                b = _mm512_xor_si512(b, _mm512_clmulepi64_epi128::<0x11>(weights, values));
            }
            // K reduction, lane by lane: x^64 = x^4+x^3+x+1. Even
            // qwords hold the reduced result; no horizontal scalar folds.
            let reduce = |v| {
                let hi = _mm512_shuffle_epi32::<0xee>(v);
                let spill = _mm512_xor_si512(
                    _mm512_srli_epi64::<63>(hi),
                    _mm512_xor_si512(_mm512_srli_epi64::<61>(hi), _mm512_srli_epi64::<60>(hi)),
                );
                let t = _mm512_xor_si512(hi, spill);
                _mm512_xor_si512(
                    v,
                    _mm512_xor_si512(
                        t,
                        _mm512_xor_si512(
                            _mm512_slli_epi64::<1>(t),
                            _mm512_xor_si512(_mm512_slli_epi64::<3>(t), _mm512_slli_epi64::<4>(t)),
                        ),
                    ),
                )
            };
            let a = reduce(a);
            let b = _mm512_shuffle_epi32::<0x44>(reduce(b));
            let mut out = [[F64::ZERO; 2]; 4];
            _mm512_storeu_si512(out.as_mut_ptr().cast(), _mm512_mask_blend_epi64(0xaa, a, b));
            out
        }
    }

    pub(super) unsafe fn base_dot(weights: &[[u64; 2]], values: &[F64]) -> [u128; 2] {
        // SAFETY: callers checked equal lengths; each complete load is in bounds.
        unsafe {
            base_dot_inner(
                weights,
                |i| _mm256_loadu_si256(values.as_ptr().add(i).cast()),
                |i| values[i],
            )
        }
    }
    pub(super) unsafe fn base_dot_by(
        weights: &[[u64; 2]],
        value: &impl Fn(usize) -> F64,
    ) -> [u128; 2] {
        // SAFETY: the temporary holds exactly four initialized callback values.
        unsafe {
            base_dot_inner(
                weights,
                |i| {
                    let v = std::array::from_fn::<_, 4, _>(|j| value(i + j));
                    _mm256_loadu_si256(v.as_ptr().cast())
                },
                value,
            )
        }
    }
    unsafe fn base_dot_inner(
        weights: &[[u64; 2]],
        load: impl Fn(usize) -> __m256i,
        tail: impl Fn(usize) -> F64,
    ) -> [u128; 2] {
        // Four K products per register. Both coordinates of each A weight
        // multiply the same original K word, without embedding each input.
        unsafe {
            let repeat = _mm512_set_epi64(3, 3, 2, 2, 1, 1, 0, 0);
            let (mut lo, mut hi) = (_mm512_setzero_si512(), _mm512_setzero_si512());
            let n = weights.len() / 4 * 4;
            for i in (0..n).step_by(4) {
                let w = _mm512_loadu_si512(weights.as_ptr().add(i).cast());
                let k = load(i);
                let k = _mm512_permutexvar_epi64(repeat, _mm512_castsi256_si512(k));
                lo = _mm512_xor_si512(lo, _mm512_clmulepi64_epi128::<0x00>(w, k));
                hi = _mm512_xor_si512(hi, _mm512_clmulepi64_epi128::<0x11>(w, k));
            }
            if n < weights.len() {
                let count = weights.len() - n;
                // Masked-out limbs are not read, including at an allocation's
                // end. The initialized K temporary supplies zero tail lanes.
                let w = _mm512_maskz_loadu_epi64(
                    ((1u16 << (2 * count)) - 1) as u8,
                    weights.as_ptr().add(n).cast(),
                );
                let k =
                    std::array::from_fn::<_, 4, _>(
                        |j| if j < count { tail(n + j) } else { F64::ZERO },
                    );
                let k = _mm512_permutexvar_epi64(
                    repeat,
                    _mm512_castsi256_si512(_mm256_loadu_si256(k.as_ptr().cast())),
                );
                lo = _mm512_xor_si512(lo, _mm512_clmulepi64_epi128::<0x00>(w, k));
                hi = _mm512_xor_si512(hi, _mm512_clmulepi64_epi128::<0x11>(w, k));
            }
            let mut lanes = [[0u128; 4]; 2];
            _mm512_storeu_si512(lanes[0].as_mut_ptr().cast(), lo);
            _mm512_storeu_si512(lanes[1].as_mut_ptr().cast(), hi);
            lanes.map(|v| v.into_iter().fold(0, |a, b| a ^ b))
        }
    }

    #[cfg(target_feature = "sse4.1")]
    pub(super) unsafe fn row_pair_dots(a: &[F128], b: &[F128], width: usize) -> (F128, F128) {
        unsafe {
            let (mut zero, mut infinity) = (WideGhashX4::zero(), WideGhashX4::zero());
            for row in (0..a.len()).step_by(2 * width) {
                for j in (row..row + width).step_by(4) {
                    let a0 = _mm512_loadu_si512(a.as_ptr().add(j).cast());
                    let a1 = _mm512_loadu_si512(a.as_ptr().add(j + width).cast());
                    let b0 = _mm512_loadu_si512(b.as_ptr().add(j).cast());
                    let b1 = _mm512_loadu_si512(b.as_ptr().add(j + width).cast());
                    zero.mul_acc(a0, b0);
                    infinity.mul_acc(_mm512_xor_si512(a0, a1), _mm512_xor_si512(b0, b1));
                }
            }
            (
                F128::from_a(zero.fold().reduce()),
                F128::from_a(infinity.fold().reduce()),
            )
        }
    }

    #[inline]
    pub(super) unsafe fn mul4(a: [F128; 4], b: [F128; 4]) -> [F128; 4] {
        // SAFETY: caller guarantees AVX-512/VPCLMUL; all loads/stores cover four elements.
        unsafe {
            let x = _mm512_loadu_si512(a.as_ptr().cast());
            let y = _mm512_loadu_si512(b.as_ptr().cast());
            let mut out = [F128::ZERO; 4];
            _mm512_storeu_si512(out.as_mut_ptr().cast(), ghash_mul_x4(x, y));
            out
        }
    }

    /// Flock WideGhashX4::mul_acc's schoolbook products, retained per lane
    /// rather than horizontally folded. Keep exact polynomial coefficients so
    /// all callers can defer their reductions as before.
    #[inline]
    pub(super) unsafe fn mul_unreduced4(a: [F128; 4], b: [F128; 4]) -> [F128Unreduced; 4] {
        // SAFETY: the cfg-gated caller supplies four initialized inputs. Each
        // store writes exactly eight limbs in its local output array.
        unsafe {
            let a = _mm512_loadu_si512(a.as_ptr().cast());
            let b = _mm512_loadu_si512(b.as_ptr().cast());
            let cross = _mm512_xor_si512(
                _mm512_clmulepi64_epi128::<0x01>(a, b),
                _mm512_clmulepi64_epi128::<0x10>(a, b),
            );
            let cross = _mm512_shuffle_epi32::<0x4e>(cross);
            let lo = _mm512_clmulepi64_epi128::<0x00>(a, b);
            let hi = _mm512_clmulepi64_epi128::<0x11>(a, b);
            let lo = _mm512_mask_xor_epi64(lo, 0xaa, lo, cross);
            let hi = _mm512_mask_xor_epi64(hi, 0x55, hi, cross);
            let (mut low, mut high) = ([0u64; 8], [0u64; 8]);
            _mm512_storeu_si512(low.as_mut_ptr().cast(), lo);
            _mm512_storeu_si512(high.as_mut_ptr().cast(), hi);
            std::array::from_fn(|i| {
                F128Unreduced(F256Unreduced {
                    r0: low[2 * i],
                    r1: low[2 * i + 1],
                    r2: high[2 * i],
                    r3: high[2 * i + 1],
                })
            })
        }
    }

    #[cfg(target_feature = "sse4.1")]
    #[inline]
    pub(super) unsafe fn dot(a: &[F128], b: &[F128]) -> F128Unreduced {
        // SAFETY: caller guarantees target features and equal input lengths.
        unsafe {
            let mut sum = WideGhashX4::zero();
            let n = a.len() / 4 * 4;
            for i in (0..n).step_by(4) {
                sum.mul_acc(
                    _mm512_loadu_si512(a.as_ptr().add(i).cast()),
                    _mm512_loadu_si512(b.as_ptr().add(i).cast()),
                );
            }
            let mut out = F128Unreduced(sum.fold());
            for i in n..a.len() {
                out ^= a[i].mul_unreduced(b[i]);
            }
            out
        }
    }

    #[cfg(target_feature = "sse4.1")]
    #[inline]
    pub(super) unsafe fn adjacent_dots(a: &[F128], b: &[F128]) -> (F128Unreduced, F128Unreduced) {
        // Same 128-bit lane selectors as Flock's AVX-512 pair-fold kernel.
        // SAFETY: caller guarantees target features and equal input lengths.
        unsafe {
            let even = _mm512_set_epi64(13, 12, 9, 8, 5, 4, 1, 0);
            let odd = _mm512_set_epi64(15, 14, 11, 10, 7, 6, 3, 2);
            let (mut zero, mut infinity) = (WideGhashX4::zero(), WideGhashX4::zero());
            let n = a.len() / 8 * 8;
            for i in (0..n).step_by(8) {
                let al = _mm512_loadu_si512(a.as_ptr().add(i).cast());
                let ah = _mm512_loadu_si512(a.as_ptr().add(i + 4).cast());
                let bl = _mm512_loadu_si512(b.as_ptr().add(i).cast());
                let bh = _mm512_loadu_si512(b.as_ptr().add(i + 4).cast());
                let (a0, a1) = (
                    _mm512_permutex2var_epi64(al, even, ah),
                    _mm512_permutex2var_epi64(al, odd, ah),
                );
                let (b0, b1) = (
                    _mm512_permutex2var_epi64(bl, even, bh),
                    _mm512_permutex2var_epi64(bl, odd, bh),
                );
                zero.mul_acc(a0, b0);
                infinity.mul_acc(_mm512_xor_si512(a0, a1), _mm512_xor_si512(b0, b1));
            }
            let (mut zero, mut infinity) =
                (F128Unreduced(zero.fold()), F128Unreduced(infinity.fold()));
            for (a, b) in a[n..]
                .as_chunks::<2>()
                .0
                .iter()
                .zip(b[n..].as_chunks::<2>().0)
            {
                zero ^= a[0].mul_unreduced(b[0]);
                infinity ^= (a[0] + a[1]).mul_unreduced(b[0] + b[1]);
            }
            (zero, infinity)
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn batched_coordinate_maps_match_scalar_and_roundtrip() {
        use super::*;
        for n in [0, 1, 3, 63, 64, 65, 129, 1025] {
            let values = (0..n)
                .map(|i| {
                    F128::new(
                        (i as u64).wrapping_mul(0x95678123abdd00ff),
                        !(i as u64).wrapping_mul(0xcdab3975123),
                    )
                })
                .collect::<Vec<_>>();
            let mut coeffs = vec![F64::ZERO; 2 * n];
            coefficient_slice(&values, &mut coeffs);
            for (v, w) in values.iter().zip(coeffs.chunks_exact(2)) {
                assert_eq!(v.to_coeffs().as_slice(), w);
            }
            let mut roundtrip = vec![F128::ZERO; n];
            from_coefficient_slice(&coeffs, &mut roundtrip);
            assert_eq!(values, roundtrip);
        }
    }

    use super::*;
    #[test]
    fn batch_embedding_matches_scalar_basis_on_partial_tiles() {
        let values = (0..1027)
            .map(|i| F64((i as u64).wrapping_mul(0x9e3779b97f4a7c15)))
            .chain((0..64).map(|i| F64(1 << i)))
            .chain([F64::ZERO, F64::ONE, F64(u64::MAX)])
            .collect::<Vec<_>>();
        for n in [0, 1, 3, 63, 64, 65, 127, 128, 1024, values.len()] {
            let mut out = vec![F128::ZERO; n];
            embed_slice(&values[..n], &mut out);
            assert_eq!(
                out,
                values[..n]
                    .iter()
                    .copied()
                    .map(F128::from)
                    .collect::<Vec<_>>()
            );
        }
    }
    #[test]
    fn prepared_base_dot_matches_direct_a_arithmetic_for_tails_and_offsets() {
        let mut seed = 0x9876_23ac_7831_45d1u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let weights = (0..1031)
            .map(|_| F128::new(next(), next()))
            .collect::<Vec<_>>();
        let values = (0..1031).map(|_| F64(next())).collect::<Vec<_>>();
        for n in [0, 1, 2, 3, 4, 7, 8, 15, 16, 63, 64, 65, 1024] {
            for offset in [0, 1, 3] {
                let w = &weights[offset..offset + n];
                let prepared = BaseDot::new(w);
                for words in [
                    &values[offset..offset + n],
                    &vec![F64::ZERO; n],
                    &vec![F64::ONE; n],
                ] {
                    let expected = w
                        .iter()
                        .zip(words)
                        .map(|(&a, &k)| a * F128::from(k))
                        .sum::<F128>();
                    assert_eq!(prepared.eval(words), expected, "n={n} offset={offset}");
                }
            }
        }
    }
    #[test]
    fn row_pair_coefficients_match_scalar_sumcheck_at_multiple_widths() {
        for width in [1, 3, 4, 16, 64, 128] {
            for rows in [0, 1, 3, 65] {
                let a = (0..2 * width * rows)
                    .map(|i| F128::new((i * 17 + 3) as u64, (i * 13 + 11) as u64))
                    .collect::<Vec<_>>();
                let b = (0..a.len())
                    .map(|i| F128::new((i * 31 + 7) as u64, (i * 43 + 19) as u64))
                    .collect::<Vec<_>>();
                let mut expected = (F128::ZERO, F128::ZERO);
                for (a, b) in a.chunks_exact(2 * width).zip(b.chunks_exact(2 * width)) {
                    for j in 0..width {
                        expected.0 += a[j] * b[j];
                        expected.1 += (a[j] + a[width + j]) * (b[j] + b[width + j]);
                    }
                }
                assert_eq!(
                    row_pair_dots(&a, &b, width),
                    expected,
                    "width={width} rows={rows}"
                );
            }
        }
    }
    #[test]
    fn flock_bulk_arithmetic_matches_scalar_and_preserves_unreduced_coefficients() {
        let mut seed = 0x8c71_32ab_9876_fedcu64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let a = (0..267)
            .map(|_| F128::new(next(), next()))
            .collect::<Vec<_>>();
        let b = (0..267)
            .map(|_| F128::new(next(), next()))
            .collect::<Vec<_>>();
        for (&a, &b) in a.as_chunks::<4>().0.iter().zip(b.as_chunks::<4>().0) {
            assert_eq!(mul4(a, b), core::array::from_fn(|i| a[i] * b[i]));
            assert_eq!(mul2([a[0], a[1]], [b[0], b[1]]), [a[0] * b[0], a[1] * b[1]]);
        }
        for n in [
            0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 63, 64, 65, 127, 128, 129, 257,
        ] {
            for offset in [0, 1, 3] {
                let (a, b) = (&a[offset..offset + n], &b[offset..offset + n]);
                let dot = a
                    .iter()
                    .zip(b)
                    .fold(F128Unreduced::ZERO, |v, (&a, &b)| v ^ a.mul_unreduced(b));
                // Compare the actual degree-254 polynomials, not just their reductions.
                assert_eq!(dot_unreduced(a, b), dot, "dot n={n} offset={offset}");
                let mut pair = (F128Unreduced::ZERO, F128Unreduced::ZERO);
                for (a, b) in a.as_chunks::<2>().0.iter().zip(b.as_chunks::<2>().0) {
                    pair.0 ^= a[0].mul_unreduced(b[0]);
                    pair.1 ^= (a[0] + a[1]).mul_unreduced(b[0] + b[1]);
                }
                assert_eq!(adjacent_dots(a, b), pair, "pairs n={n} offset={offset}");
                for r in [F128::ZERO, F128::ONE, F128::new(0x1234567, 0xabcdef)] {
                    let mut out = vec![F128::ZERO; n / 2];
                    fold_adjacent(&mut out, &a[..2 * (n / 2)], r);
                    for (actual, p) in out.iter().zip(a.as_chunks::<2>().0) {
                        assert_eq!(*actual, p[0] + r * (p[0] + p[1]));
                    }
                }
            }
        }
        let weights = a[..24]
            .as_chunks::<8>()
            .0
            .iter()
            .map(Weights8::new)
            .collect::<Vec<_>>();
        let words = (0..24).map(|_| F64(next())).collect::<Vec<_>>();
        let expected = a[..24]
            .iter()
            .zip(&words)
            .fold(F128Unreduced::ZERO, |v, (&a, &k)| {
                v ^ a.mul_base_unreduced(k)
            });
        assert_eq!(dot_base(&weights, &words), expected);
    }

    #[test]
    fn pair_folding_handles_the_original_eight_byte_abi_without_aligned_views() {
        #[repr(C, align(16))]
        struct Offset {
            prefix: u64,
            values: [F128; 18],
        }
        let src = Offset {
            prefix: 0,
            values: core::array::from_fn(|i| F128::new(7 * i as u64 + 3, 11 * i as u64 + 5)),
        };
        let mut dst = Offset {
            prefix: 0,
            values: [F128::ZERO; 18],
        };
        assert_eq!(core::mem::align_of::<F128>(), 8);
        assert!(!src.values.as_ptr().cast::<A>().is_aligned());
        let r = F128::new(17, 31);
        fold_adjacent(&mut dst.values[..9], &src.values, r);
        for (out, p) in dst.values[..9].iter().zip(src.values.as_chunks::<2>().0) {
            assert_eq!(*out, p[0] + r * (p[0] + p[1]));
        }
    }

    #[test]
    fn quadratic_coordinates_and_unreduced_products_agree_with_flock() {
        for i in 0..32u64 {
            let a = F128::new(
                i.wrapping_mul(0x123456789abcdef),
                i.wrapping_mul(0xfedcba987654321),
            );
            let b = F128::new(
                i.wrapping_mul(0xdeadbeef) + 3,
                i.wrapping_mul(0xcafebabe) + 7,
            );
            let [lo, hi] = a.to_coeffs();
            assert_eq!(F128::from_coeffs(lo, hi), a);
            assert_eq!(a.mul_unreduced(b).reduce(), a * b);
            assert_eq!(
                (a.mul_unreduced(b) ^ b.mul_unreduced(a + F128::ONE)).reduce(),
                b
            );
            if !a.is_zero() {
                assert_eq!(a * a.inv(), F128::ONE);
            }
            let word = F64(i.rotate_left(61));
            assert_eq!(a.mul_base(word), a * F128::from(word));
            assert_eq!(F128::from(word).as_base(), Some(word));
        }
    }
}

// The K NTT needs this base-field reduction independently of the extension basis.
// Extracted unchanged from the pinned gf2_64x2::x86_64 implementation.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "vpclmulqdq",
    target_feature = "avx512f"
))]
pub mod x86_64 {
    use core::arch::x86_64::*;
    /// `g(spill)` per top nibble `n` of a high word: `spill = n ^ n>>1 ^ n>>3` are the bits that
    /// `g(hi) = hi * (x^4 + x^3 + x + 1)` pushes past x^63, and `g(spill)` fits a byte.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    const G_SPILL: __m512i = {
        let mut words = [0u64; 8];
        let mut n = 0;
        while n < 16 {
            let spill = n ^ (n >> 1) ^ (n >> 3);
            let g = (spill ^ (spill << 1) ^ (spill << 3) ^ (spill << 4)) as u8 as u64;
            // The table fills each 128-bit lane, as the in-lane byte shuffle reads it.
            let mut lane = 0;
            while lane < 4 {
                words[2 * lane + n / 8] |= g << (8 * (n % 8));
                lane += 1;
            }
            n += 1;
        }
        crate::simd::from_words(words)
    };

    /// Lane-wise base reduction on eight qwords:
    /// `lo ^ g(hi) ^ g(spill)`, with `g(y) = y ^ y<<1 ^ y<<3 ^ y<<4 = z ^ z<<3` for `z = y ^ y<<1`, and
    /// `g(spill)` one in-lane byte lookup on the top nibble of `hi`.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    #[inline]
    #[target_feature(enable = "avx512f", enable = "avx512bw")]
    pub(crate) fn reduce_lanes512(lo: __m512i, hi: __m512i) -> __m512i {
        let g_spill = _mm512_shuffle_epi8(G_SPILL, _mm512_srli_epi64::<60>(hi));
        let z = _mm512_xor_si512(hi, _mm512_slli_epi64::<1>(hi));
        _mm512_xor_si512(
            _mm512_ternarylogic_epi64::<0x96>(lo, z, g_spill),
            _mm512_slli_epi64::<3>(z),
        )
    }

    /// [`reduce_halves256`] on eight qwords.
    ///
    /// # Safety
    ///
    /// Requires the `avx512f` and `avx512bw` target features.
    #[cfg(all(target_feature = "vpclmulqdq", target_feature = "avx512f"))]
    #[inline]
    #[target_feature(enable = "avx512f", enable = "avx512bw")]
    pub fn reduce_halves512(even: __m512i, odd: __m512i) -> __m512i {
        reduce_lanes512(
            _mm512_unpacklo_epi64(even, odd),
            _mm512_unpackhi_epi64(even, odd),
        )
    }
}

#[cfg(test)]
#[test]
fn four_wide_products_preserve_every_unreduced_coefficient() {
    for k in 0..100 {
        let a = std::array::from_fn(|i| {
            F128::new(
                (7 * k + i + 3) as u64 * 0x123456789ab,
                (17 * k + i + 1) as u64 * 0x987654321,
            )
        });
        let b = std::array::from_fn(|i| {
            F128::new(
                !(19 * k + i + 7) as u64,
                ((3 * k + i + 11) as u64).rotate_left(31),
            )
        });
        assert_eq!(
            mul_unreduced4(a, b),
            std::array::from_fn(|i| a[i].mul_unreduced(b[i]))
        );
    }
}

#[cfg(test)]
#[test]
fn computed_mixed_dot_matches_noncontiguous_scalar_inputs() {
    for n in [0, 1, 3, 4, 5, 17, 64, 101] {
        let weights = (0..n)
            .map(|i| {
                F128::new(
                    (i as u64 + 7).wrapping_mul(0x9e3779b97f4a7c15),
                    !(i as u64 + 3),
                )
            })
            .collect::<Vec<_>>();
        let source = (0..2 * n + 1)
            .map(|i| F64((i as u64 + 17).wrapping_mul(0x123456789abcdef)))
            .collect::<Vec<_>>();
        let expected: F128 = weights
            .iter()
            .enumerate()
            .map(|(i, &w)| w * F128::from(source[2 * i + 1]))
            .sum();
        let [a, b] = BaseDot::new(&weights).eval_coefficients_by(|i| source[2 * i + 1]);
        assert_eq!(F128::from_coeffs(a, b), expected);
        let inputs = std::array::from_fn::<_, 4, _>(|lane| {
            source
                .iter()
                .map(|v| F64(v.0.rotate_left((lane * 17) as u32) ^ lane as u64))
                .collect::<Vec<_>>()
        });
        let actual = BaseDot::new(&weights)
            .eval_coefficients4_by(|i| std::array::from_fn(|lane| inputs[lane][2 * i + 1]));
        for lane in 0..4 {
            let expected: F128 = weights
                .iter()
                .enumerate()
                .map(|(i, &w)| w * F128::from(inputs[lane][2 * i + 1]))
                .sum();
            assert_eq!(
                F128::from_coeffs(actual[lane][0], actual[lane][1]),
                expected,
                "n={n}, lane={lane}"
            );
        }
    }
}
