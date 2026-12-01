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
pub fn mul2(a: [F128; 2], b: [F128; 2]) -> [F128; 2] {
    std::array::from_fn(|i| a[i] * b[i])
}
pub fn mul4(a: [F128; 4], b: [F128; 4]) -> [F128; 4] {
    std::array::from_fn(|i| a[i] * b[i])
}
pub fn mul_unreduced4(a: [F128; 4], b: [F128; 4]) -> [F128Unreduced; 4] {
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
        .zip(k.chunks_exact(8))
        .fold(F128Unreduced::ZERO, |sum, (w, k)| {
            (0..8).fold(sum, |s, i| s ^ w.get(i).mul_base_unreduced(k[i]))
        })
}

#[cfg(test)]
mod tests {
    use super::*;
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
