//! Exact four-lane GHASH lincheck arithmetic; deferred product reductions.
use core::arch::x86_64::*;
use flock_field::{
    F128,
    gf2_128::x86_64::{WideGhashX4, ghash_mul_x4},
};

pub(crate) unsafe fn dot(a: &[F128], b: &[F128]) -> F128 {
    assert_eq!(a.len(), b.len());
    unsafe {
        let mut acc = WideGhashX4::zero();
        let n = a.len() / 4 * 4;
        for i in (0..n).step_by(4) {
            acc.mul_acc(
                _mm512_loadu_si512(a.as_ptr().add(i).cast()),
                _mm512_loadu_si512(b.as_ptr().add(i).cast()),
            );
        }
        let mut out = acc.fold().reduce();
        for i in n..a.len() {
            out += a[i] * b[i];
        }
        out
    }
}
pub(crate) unsafe fn eval(cl: &[F128], ch: &[F128], zl: &[F128], zh: &[F128]) -> (F128, F128) {
    assert_eq!(cl.len(), ch.len());
    assert_eq!(cl.len(), zl.len());
    assert_eq!(cl.len(), zh.len());
    unsafe {
        let (mut one, mut inf) = (WideGhashX4::zero(), WideGhashX4::zero());
        let n = cl.len() / 4 * 4;
        for i in (0..n).step_by(4) {
            let (c0, c1, z0, z1) = (
                _mm512_loadu_si512(cl.as_ptr().add(i).cast()),
                _mm512_loadu_si512(ch.as_ptr().add(i).cast()),
                _mm512_loadu_si512(zl.as_ptr().add(i).cast()),
                _mm512_loadu_si512(zh.as_ptr().add(i).cast()),
            );
            one.mul_acc(c1, z1);
            inf.mul_acc(_mm512_xor_si512(c0, c1), _mm512_xor_si512(z0, z1));
        }
        let (mut one, mut inf) = (one.fold().reduce(), inf.fold().reduce());
        for i in n..cl.len() {
            one += ch[i] * zh[i];
            inf += (cl[i] + ch[i]) * (zl[i] + zh[i]);
        }
        (one, inf)
    }
}
pub(crate) unsafe fn fold(lo: &mut [F128], hi: &[F128], r: F128) {
    assert_eq!(lo.len(), hi.len());
    unsafe {
        let rv = _mm512_set_epi64(
            r.hi as i64,
            r.lo as i64,
            r.hi as i64,
            r.lo as i64,
            r.hi as i64,
            r.lo as i64,
            r.hi as i64,
            r.lo as i64,
        );
        let n = lo.len() / 4 * 4;
        for i in (0..n).step_by(4) {
            let a = _mm512_loadu_si512(lo.as_ptr().add(i).cast());
            let b = _mm512_loadu_si512(hi.as_ptr().add(i).cast());
            _mm512_storeu_si512(
                lo.as_mut_ptr().add(i).cast(),
                _mm512_xor_si512(a, ghash_mul_x4(rv, _mm512_xor_si512(a, b))),
            );
        }
        for i in n..lo.len() {
            lo[i] += r * (lo[i] + hi[i]);
        }
    }
}
pub(crate) unsafe fn fused(
    c0: &mut [F128],
    c1: &mut [F128],
    c2: &[F128],
    c3: &[F128],
    z0: &mut [F128],
    z1: &mut [F128],
    z2: &[F128],
    z3: &[F128],
    r: F128,
) -> (F128, F128) {
    let len = c0.len();
    assert!(
        [
            c1.len(),
            c2.len(),
            c3.len(),
            z0.len(),
            z1.len(),
            z2.len(),
            z3.len()
        ]
        .into_iter()
        .all(|n| n == len)
    );
    unsafe {
        let rv = _mm512_set_epi64(
            r.hi as i64,
            r.lo as i64,
            r.hi as i64,
            r.lo as i64,
            r.hi as i64,
            r.lo as i64,
            r.hi as i64,
            r.lo as i64,
        );
        let (mut one, mut inf) = (WideGhashX4::zero(), WideGhashX4::zero());
        let n = len / 4 * 4;
        for i in (0..n).step_by(4) {
            let load = |s: &[F128]| _mm512_loadu_si512(s.as_ptr().add(i).cast());
            let interp = |a, b| _mm512_xor_si512(a, ghash_mul_x4(rv, _mm512_xor_si512(a, b)));
            let (a, b, x, y) = (
                interp(load(c0), load(c2)),
                interp(load(c1), load(c3)),
                interp(load(z0), load(z2)),
                interp(load(z1), load(z3)),
            );
            one.mul_acc(b, y);
            inf.mul_acc(_mm512_xor_si512(a, b), _mm512_xor_si512(x, y));
            _mm512_storeu_si512(c0.as_mut_ptr().add(i).cast(), a);
            _mm512_storeu_si512(c1.as_mut_ptr().add(i).cast(), b);
            _mm512_storeu_si512(z0.as_mut_ptr().add(i).cast(), x);
            _mm512_storeu_si512(z1.as_mut_ptr().add(i).cast(), y);
        }
        let (mut one, mut inf) = (one.fold().reduce(), inf.fold().reduce());
        for i in n..len {
            c0[i] += r * (c0[i] + c2[i]);
            c1[i] += r * (c1[i] + c3[i]);
            z0[i] += r * (z0[i] + z2[i]);
            z1[i] += r * (z1[i] + z3[i]);
            one += c1[i] * z1[i];
            inf += (c0[i] + c1[i]) * (z0[i] + z1[i]);
        }
        (one, inf)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn native_lincheck_kernels_match_scalar_on_tails_and_boolean_challenges() {
        let mut seed = 0x8f32_9876_1234_ae73u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for n in [0, 1, 3, 4, 7, 8, 15, 16, 63, 64, 65, 1025] {
            let tables: [Vec<F128>; 8] =
                std::array::from_fn(|_| (0..n).map(|_| F128::new(next(), next())).collect());
            let dot = |a: &[F128], b: &[F128]| {
                a.iter()
                    .zip(b)
                    .map(|(&a, &b)| a * b)
                    .fold(F128::ZERO, |a, b| a + b)
            };
            assert_eq!(
                unsafe { super::dot(&tables[0], &tables[1]) },
                dot(&tables[0], &tables[1])
            );
            let scalar_eval = |t: &[Vec<F128>; 8]| {
                let mut e = (F128::ZERO, F128::ZERO);
                for i in 0..n {
                    e.0 += t[1][i] * t[5][i];
                    e.1 += (t[0][i] + t[1][i]) * (t[4][i] + t[5][i]);
                }
                e
            };
            assert_eq!(
                unsafe { eval(&tables[0], &tables[1], &tables[4], &tables[5]) },
                scalar_eval(&tables)
            );
            for r in [F128::ZERO, F128::ONE, F128::new(next(), next())] {
                let mut expected = tables.clone();
                for i in 0..n {
                    for (lo, hi) in [(0, 2), (1, 3), (4, 6), (5, 7)] {
                        expected[lo][i] = tables[lo][i] + r * (tables[lo][i] + tables[hi][i]);
                    }
                }
                let mut folded = tables[0].clone();
                unsafe { fold(&mut folded, &tables[2], r) };
                assert_eq!(folded, expected[0]);
                let mut actual = tables.clone();
                let [c0, c1, c2, c3, z0, z1, z2, z3] = &mut actual;
                let message = unsafe { fused(c0, c1, c2, c3, z0, z1, z2, z3, r) };
                assert_eq!(actual, expected);
                assert_eq!(message, scalar_eval(&expected));
            }
        }
    }
}
