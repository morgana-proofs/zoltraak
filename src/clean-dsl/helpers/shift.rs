//! Variable shifts via a low-ones mask and a base field product.
use super::{gf64, u1, u2, u4, u8, u16, u32, zext};
use crate::clean_dsl::{Aff, Builder, buffer_op, scoped};

buffer_op! {
    fn shift_exec<const RIGHT: usize>(x: 64, y: 64) -> 64 {
        let (x, y) = (u64::from_le_bytes(x), u64::from_le_bytes(y));
        let result = if y >= 64 { 0 } else if RIGHT == 1 { x >> y } else { x << y };
        result.to_le_bytes()
    }
}

buffer_op! {
    fn low_six(y: 64) -> 6 { [y[0]] }
}

buffer_op! {
    fn reverse_word(x: 64) -> 64 { u64::from_le_bytes(x).reverse_bits().to_le_bytes() }
}

// Prefix OR of the excess count bits. Its top bit indicates y >= 64.
buffer_op! {
    fn excess_prefix(y: 64) -> 64 {
        let high = u64::from_le_bytes(y) >> 6;
        (high | high.wrapping_neg()).to_le_bytes()
    }
}

// p = high | (p << 1) uniquely fixes the prefix, starting at bit zero.
buffer_op! {
    fn prefix_terms(y: 64, p: 64) -> [64; 4] {
        let high = u64::from_le_bytes(y) >> 6;
        let p = u64::from_le_bytes(p);
        [!high, !(p << 1), !p, (p >> 63).wrapping_sub(1)].map(u64::to_le_bytes)
    }
}

buffer_op! {
    fn make_mask_folds(y: 6) -> (64, 32, 16, 8, 4, 2) {
        let y = y[0];
        (
            ((1u64 << y) - 1).to_le_bytes(),
            ((1u32 << (y >> 1)) - 1).to_le_bytes(),
            ((1u16 << (y >> 2)) - 1).to_le_bytes(),
            [(1u8 << (y >> 3)) - 1],
            [(1u8 << (y >> 4)) - 1],
            [(1u8 << (y >> 5)) - 1],
        )
    }
}

buffer_op! {
    fn shift_bits(y: 6) -> [1; 6] {
        std::array::from_fn(|i| [(y[0] >> i) & 1])
    }
}

// The constrained mask has at most 63 low ones. In the polynomial basis
// (1 + X) * mask + 1 = X^y, with no field reduction needed.
buffer_op! {
    fn shift_factors(mask: 64) -> (64, 64) {
        let m = u64::from_le_bytes(mask);
        ((!m.reverse_bits()).to_le_bytes(), (m ^ (m << 1) ^ 1).to_le_bytes())
    }
}

scoped! {
    /// Shift a 64-bit word left by a six-bit count, discarding the high bits.
    pub fn lsh64(b: &mut Builder, x: impl Into<Aff<64>>, y: impl Into<Aff<6>>) -> Aff<64> {
        let count = zext!(b, 6 => 64, y);
        shift64::<0>(b, x.into(), count, false)
    }
}

scoped! {
    /// Shift a 64-bit word right by a six-bit count, shifting in zeros.
    pub fn rsh64(b: &mut Builder, x: impl Into<Aff<64>>, y: impl Into<Aff<6>>) -> Aff<64> {
        let count = zext!(b, 6 => 64, y);
        shift64::<1>(b, x.into(), count, false)
    }
}

buffer_op! {
    fn low_word<const N: usize, const B: usize>(x: 64) -> {N; B} {
        *x.first_chunk::<B>().unwrap()
    }
}

// Zero extension before the shift and truncation afterwards handle counts
// in N..64 for narrower words. Only counts >= 64 need a separate check.
pub(super) fn shift<const N: usize, const B: usize, const RIGHT: usize>(
    b: &mut Builder,
    x: Aff<N>,
    y: Aff<N>,
) -> Aff<N> {
    let x = zext::<N, B, 64, 8>(b, x);
    let y = zext::<N, B, 64, 8>(b, y);
    let result = shift64::<RIGHT>(b, x, y, N > 6);
    b.affine((result,), low_word::<N, B>())
}

fn shift64<const RIGHT: usize>(b: &mut Builder, x: Aff<64>, count: Aff<64>, wide: bool) -> Aff<64> {
    let shifted = b.static_advice((x, count), shift_exec::<RIGHT>());
    let y = b.affine((count,), low_six());
    let x = if wide {
        let prefix = b.static_advice((count,), excess_prefix());
        let prefix = b.to_wtns(prefix);
        let [a, rhs, c, allowed] = b.affine((count, prefix), prefix_terms());
        b.assert_and(a, rhs, c);
        b.and(x, allowed).into()
    } else {
        x
    };

    let (m64, m32, m16, m8, m4, m2) = b.static_advice((y,), make_mask_folds());
    let mask64 = b.to_wtns(m64);
    let mask32 = b.to_wtns(m32);
    let mask16 = b.to_wtns(m16);
    let mask8 = b.to_wtns(m8);
    let mask4 = b.to_wtns(m4);
    let mask2 = b.to_wtns(m2);

    // Read y from the high bit down. Each prefix k becomes 2k + the next bit.
    let [y0, y1, y2, y3, y4, y5] = b.affine((y,), shift_bits());
    let mask1 = b.constant::<1>([0]);
    u1::assert_mask_double(b, mask1, y5, mask2);
    u2::assert_mask_double(b, mask2, y4, mask4);
    u4::assert_mask_double(b, mask4, y3, mask8);
    u8::assert_mask_double(b, mask8, y2, mask16);
    u16::assert_mask_double(b, mask16, y1, mask32);
    u32::assert_mask_double(b, mask32, y0, mask64);

    // Bit reversal lets both directions use the same left-shift relation.
    let x = if RIGHT == 1 {
        b.affine((x,), reverse_word())
    } else {
        x
    };
    let (clear, shift) = b.affine((mask64,), shift_factors());
    let x_clear = b.and(x, clear);
    let result = b.to_wtns(shifted).into();
    let left = if RIGHT == 1 {
        b.affine((result,), reverse_word())
    } else {
        result
    };
    gf64::assert_mul(b, x_clear, shift, left);
    result
}
