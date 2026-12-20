//! Bitwise operations on little-endian words. The typed modules supply byte counts.
use crate::clean_dsl::{Aff, Builder, buffer_op};

buffer_op! {
    fn word_xor<const N: usize, const B: usize>(x: {N; B}, y: {N; B}) -> {N; B} {
        let mut out = [0; B];
        for (i, dst) in out.chunks_mut(8).enumerate() {
            let read = |word: &[u8]| {
                let mut bytes = [0; 8];
                bytes[..dst.len()].copy_from_slice(&word[i * 8..i * 8 + dst.len()]);
                u64::from_le_bytes(bytes)
            };
            let value = read(&x) ^ read(&y);
            dst.copy_from_slice(&value.to_le_bytes()[..dst.len()]);
        }
        out
    }
}

pub fn xor<const N: usize, const B: usize>(
    b: &mut Builder,
    x: impl Into<Aff<N>>,
    y: impl Into<Aff<N>>,
) -> Aff<N> {
    b.affine((x.into(), y.into()), word_xor::<N, B>())
}

/// Addition of a fixed bit vector over F2. The builder masks unused high bits.
pub fn xor_const<const N: usize, const B: usize>(
    b: &mut Builder,
    x: impl Into<Aff<N>>,
    value: [u8; B],
) -> Aff<N> {
    let constant = b.constant::<N>(value);
    xor::<N, B>(b, x, constant)
}

buffer_op! {
    fn word_shift<const N: usize, const B: usize, const RIGHT: usize, const SHIFT: usize>(
        x: {N; B}
    ) -> {N; B} {
        if SHIFT >= N { return [0; B]; }
        let (words, bits) = (SHIFT / 64, SHIFT % 64);
        let read = |i: usize| {
            if i >= B.div_ceil(8) { return 0; }
            let mut bytes = [0; 8];
            let src = &x[i * 8..B.min(i * 8 + 8)];
            bytes[..src.len()].copy_from_slice(src);
            u64::from_le_bytes(bytes) as u128
        };
        let mut out = [0; B];
        for (i, dst) in out.chunks_mut(8).enumerate() {
            let value = if RIGHT == 1 {
                let j = i + words;
                (read(j) | (read(j + 1) << 64)) >> bits
            } else {
                let j = i.wrapping_sub(words);
                ((read(j) << 64 | read(j.wrapping_sub(1))) << bits) >> 64
            };
            dst.copy_from_slice(&value.to_le_bytes()[..dst.len()]);
        }
        out
    }
}

pub fn shl_const<const SHIFT: usize, const N: usize, const B: usize>(
    b: &mut Builder,
    x: impl Into<Aff<N>>,
) -> Aff<N> {
    b.affine((x.into(),), word_shift::<N, B, 0, SHIFT>())
}

pub fn shr_const<const SHIFT: usize, const N: usize, const B: usize>(
    b: &mut Builder,
    x: impl Into<Aff<N>>,
) -> Aff<N> {
    b.affine((x.into(),), word_shift::<N, B, 1, SHIFT>())
}

buffer_op! {
    fn extend_bits<const N: usize, const B: usize, const M: usize, const C: usize, const SIGNED: usize>(
        x: {N; B}
    ) -> {M; C} {
        if SIGNED == 1 && C <= 8 {
            let mut bytes = [0; 8];
            bytes[..B].copy_from_slice(&x);
            let shift = 64usize.wrapping_sub(N);
            let signed = (i64::from_le_bytes(bytes) << shift) >> shift;
            return std::array::from_fn(|i| signed.to_le_bytes()[i]);
        }
        let sign = if SIGNED == 1 { x[B - 1] >> ((N - 1) % 8) } else { 0 };
        let fill = 0u8.wrapping_sub(sign);
        let mut out = [fill; C];
        out[..B].copy_from_slice(&x);
        if !N.is_multiple_of(8) { out[B - 1] |= fill << (N % 8); }
        out
    }
}

pub fn zext<const N: usize, const B: usize, const M: usize, const C: usize>(
    b: &mut Builder,
    x: impl Into<Aff<N>>,
) -> Aff<M> {
    const { assert!(N > 0 && M >= N) }
    b.affine((x.into(),), extend_bits::<N, B, M, C, 0>())
}

pub fn sext<const N: usize, const B: usize, const M: usize, const C: usize>(
    b: &mut Builder,
    x: impl Into<Aff<N>>,
) -> Aff<M> {
    const { assert!(N > 0 && M >= N) }
    b.affine((x.into(),), extend_bits::<N, B, M, C, 1>())
}

/// Extend the low N bits to M bits with zeroes.
#[macro_export]
macro_rules! zext {
    ($b:expr, $n:expr => $m:expr, $x:expr $(,)?) => {
        $crate::clean_dsl::helpers::zext::<
            { $n },
            { ($n as usize).div_ceil(8) },
            { $m },
            { ($m as usize).div_ceil(8) },
        >($b, $x)
    };
}

/// Extend the low N bits to M bits by repeating the sign bit.
#[macro_export]
macro_rules! sext {
    ($b:expr, $n:expr => $m:expr, $x:expr $(,)?) => {
        $crate::clean_dsl::helpers::sext::<
            { $n },
            { ($n as usize).div_ceil(8) },
            { $m },
            { ($m as usize).div_ceil(8) },
        >($b, $x)
    };
}
