//! Safe slice entry points to upstream Flock bulk GHASH kernels.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "vpclmulqdq",
    target_feature = "sse4.1"
))]
use flock_core::field::F128 as A;

/// Native four-lane GHASH dot product, with one deferred reduction.
pub fn dot(left: &[crate::E], right: &[crate::E]) -> crate::E {
    assert_eq!(left.len(), right.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq",
        target_feature = "sse4.1"
    ))]
    {
        use flock_core::field::gf2_128::x86_64::WideGhashX4;
        // SAFETY: cfg supplies all instructions; load4 reads fields of four
        // checked elements and never assumes E has the F128 memory layout.
        unsafe {
            let mut sum = WideGhashX4::zero();
            let n = left.len() / 4 * 4;
            for i in (0..n).step_by(4) {
                sum.mul_acc(load4(&left[i..i + 4]), load4(&right[i..i + 4]));
            }
            let mut result = sum.fold().reduce();
            for (&a, &b) in left[n..].iter().zip(&right[n..]) {
                result += A::new(a.c0, a.c1) * A::new(b.c0, b.c1);
            }
            return crate::E::new(result.lo, result.hi);
        }
    }
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq",
        target_feature = "sse4.1"
    )))]
    left.iter()
        .zip(right)
        .fold(crate::transcript::ZERO, |sum, (&a, &b)| sum + a * b)
}

/// Square a vector with Flock's four-lane GHASH kernel.
pub fn square_slice(values: &mut [crate::E]) {
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq",
        target_feature = "sse4.1"
    ))]
    {
        use core::arch::x86_64::*;
        use flock_core::field::gf2_128::x86_64::ghash_mul_x4;
        let n = values.len() / 4 * 4;
        for i in (0..n).step_by(4) {
            // SAFETY: E's flock-field representation has the same two ordered
            // limbs as Flock F128, checked below. Four elements are in bounds.
            unsafe {
                let a = load4(&values[i..i + 4]);
                _mm512_storeu_si512(values.as_mut_ptr().add(i).cast(), ghash_mul_x4(a, a));
            }
        }
        for v in &mut values[n..] {
            *v = v.square();
        }
    }
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq",
        target_feature = "sse4.1"
    )))]
    for v in values {
        *v = v.square();
    }
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "vpclmulqdq",
    target_feature = "sse4.1"
))]
unsafe fn load4(values: &[crate::E]) -> core::arch::x86_64::__m512i {
    debug_assert_eq!(values.len(), 4);
    const {
        assert!(std::mem::size_of::<crate::E>() == 16);
        assert!(std::mem::offset_of!(crate::E, c0) == 0);
        assert!(std::mem::offset_of!(crate::E, c1) == 8);
    }
    // SAFETY: four initialized E values have the checked limb layout. The
    // unaligned load requires no stronger alignment than the source slice.
    unsafe { core::arch::x86_64::_mm512_loadu_si512(values.as_ptr().cast()) }
}

#[cfg(test)]
#[test]
fn bulk_verifier_arithmetic_matches_scalar_with_tails() {
    use crate::E;
    use crate::transcript::ZERO;
    for n in [0, 1, 3, 4, 5, 17, 64, 101] {
        let a = (0..n)
            .map(|i| {
                E::new(
                    (i as u64 + 3).wrapping_mul(0x9e3779b97f4a7c15),
                    (i as u64 + 7).wrapping_mul(0x123456789abcdef),
                )
            })
            .collect::<Vec<_>>();
        for b in [
            vec![ZERO; n],
            vec![crate::transcript::ONE; n],
            a.iter().map(|v| E::new(v.c1, v.c0)).collect(),
        ] {
            let expected = a.iter().zip(&b).fold(ZERO, |s, (&a, &b)| s + a * b);
            assert_eq!(dot(&a, &b), expected);
        }
        let mut squared = a.clone();
        square_slice(&mut squared);
        assert_eq!(squared, a.iter().map(|v| v.square()).collect::<Vec<_>>());
    }
}

pub fn scale_slice(values: &mut [crate::E], scale: crate::E) {
    if scale == crate::transcript::ONE {
        return;
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq",
        target_feature = "sse4.1"
    ))]
    {
        use core::arch::x86_64::*;
        use flock_core::field::gf2_128::x86_64::ghash_mul_x4;
        let n = values.len() / 4 * 4;
        // SAFETY: cfg supplies the instructions; all four-element accesses are
        // in bounds and load4 checks the common two-limb representation.
        unsafe {
            let s = load4(&[scale; 4]);
            for i in (0..n).step_by(4) {
                _mm512_storeu_si512(
                    values.as_mut_ptr().add(i).cast(),
                    ghash_mul_x4(load4(&values[i..i + 4]), s),
                );
            }
        }
        for v in &mut values[n..] {
            *v *= scale;
        }
    }
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq",
        target_feature = "sse4.1"
    )))]
    for v in values {
        *v *= scale;
    }
}

/// Equality weights in low-bit-first order, using Flock's four-lane arithmetic.
pub fn equality_table(point: &[crate::E]) -> Vec<crate::E> {
    use crate::transcript::{ONE, ZERO};
    let mut values = vec![ONE];
    for &r in point {
        let n = values.len();
        values.resize(2 * n, ZERO);
        let (lo, hi) = values.split_at_mut(n);
        hi.copy_from_slice(lo);
        scale_slice(hi, r);
        for (lo, &hi) in lo.iter_mut().zip(hi.iter()) {
            *lo += hi;
        }
    }
    values
}

/// A bounded interval of an equality table; never allocate the full PCS cube.
pub fn equality_range(point: &[crate::E], first: usize, count: usize) -> Vec<crate::E> {
    use crate::transcript::{ZERO, eq_index};
    let mut output = vec![ZERO; count];
    let count = count.min((1usize << point.len()).saturating_sub(first));
    let mut i = 0;
    while i < count {
        let bits = ((count - i).ilog2() as usize).min((first + i).trailing_zeros() as usize);
        let n = 1usize << bits;
        let mut low = equality_table(&point[..bits]);
        scale_slice(&mut low, eq_index(&point[bits..], (first + i) >> bits));
        output[i..i + n].copy_from_slice(&low);
        i += n;
    }
    output
}

#[cfg(test)]
#[test]
fn bounded_equality_tables_match_every_index_and_zero_out_overflow() {
    use crate::{
        E,
        transcript::{ZERO, eq_index, eq_kernel},
    };
    for vars in [0, 1, 3, 7, 13] {
        let point = (0..vars)
            .map(|i| E::new(11 * i as u64 + 17, 19 * i as u64 + 3))
            .collect::<Vec<_>>();
        assert_eq!(equality_table(&point), eq_kernel(&point));
        for first in [0, 1, 3, 17, 125, 8191, 8193] {
            for count in [0, 1, 3, 17, 65, 301] {
                let expected = (first..first + count)
                    .map(|i| {
                        if i < 1 << vars {
                            eq_index(&point, i)
                        } else {
                            ZERO
                        }
                    })
                    .collect::<Vec<_>>();
                assert_eq!(equality_range(&point, first, count), expected);
            }
        }
    }
}
