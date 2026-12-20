//! Width-specific wrappers supply the byte lengths required by buffer_op!.
use super::{
    add::{add, assert_sum, sub, wrapping},
    affine, majority,
};
use crate::clean_dsl::{A1, Aff, Builder, scoped};

// The variable shift circuit is defined up to the base field width.
macro_rules! shifts {
    (128) => {};
    (256) => {};
    ($bits:literal) => {
        scoped! {
            /// Logical left shift. Counts at least the word width give zero.
            pub fn shl(b: &mut Builder, x: impl Into<Aff<$bits>>, y: impl Into<Aff<$bits>>) -> Aff<$bits> {
                super::super::shift::shift::<$bits, B, 0>(b, x.into(), y.into())
            }
        }
        scoped! {
            /// Logical right shift. Counts at least the word width give zero.
            pub fn shr(b: &mut Builder, x: impl Into<Aff<$bits>>, y: impl Into<Aff<$bits>>) -> Aff<$bits> {
                super::super::shift::shift::<$bits, B, 1>(b, x.into(), y.into())
            }
        }
    };
}

macro_rules! unsigned {
    ($($name:ident = $bits:tt $({$($extra:item)*})?),* $(,)?) => {$(
        pub mod $name {
            use super::{A1, Aff, Builder, add, affine, assert_sum, majority, scoped, sub, wrapping};
            use crate::clean_dsl::Src;
            const B: usize = ($bits as usize).div_ceil(8);

            $($($extra)*)?
            shifts!($bits);

            pub fn xor(b: &mut Builder, x: impl Into<Aff<$bits>>, y: impl Into<Aff<$bits>>) -> Aff<$bits> {
                affine::xor::<$bits, B>(b, x, y)
            }

            pub fn xor_const(b: &mut Builder, x: impl Into<Aff<$bits>>, value: [u8; B]) -> Aff<$bits> {
                affine::xor_const::<$bits, B>(b, x, value)
            }

            pub fn shl_const<const COUNT: usize>(b: &mut Builder, x: impl Into<Aff<$bits>>) -> Aff<$bits> {
                affine::shl_const::<COUNT, $bits, B>(b, x)
            }

            pub fn shr_const<const COUNT: usize>(b: &mut Builder, x: impl Into<Aff<$bits>>) -> Aff<$bits> {
                affine::shr_const::<COUNT, $bits, B>(b, x)
            }

            /// Compute a bitwise majority with one witness and one AND row.
            pub fn maj3(b: &mut Builder, x: impl Into<Aff<$bits>>,
                y: impl Into<Aff<$bits>>, z: impl Into<Aff<$bits>>) -> Src<$bits> {
                majority::maj3::<$bits, B>(b, x.into(), y.into(), z.into())
            }

            /// Check a proposed bitwise majority without allocating a witness.
            pub fn assert_maj3(b: &mut Builder, x: impl Into<Aff<$bits>>,
                y: impl Into<Aff<$bits>>, z: impl Into<Aff<$bits>>, result: impl Into<Aff<$bits>>) {
                majority::assert_maj3::<$bits, B>(b, x.into(), y.into(), z.into(), result.into())
            }

            /// Given k low ones with k below the input width, check that the
            /// twice-as-wide result has 2k + bit low ones.
            pub fn assert_mask_double(b: &mut Builder, mask: impl Into<Aff<$bits>>,
                bit: impl Into<A1>, result: impl Into<Aff<{ 2 * $bits }>>) {
                const N: usize = 2 * $bits;
                majority::assert_mask_double::<$bits, B, N, { N.div_ceil(8) }>(
                    b, mask.into(), bit.into(), result.into(),
                );
            }

            scoped! {
                /// Return the low word and carry of x + y + cin.
                pub fn carrying_add(b: &mut Builder, x: impl Into<Aff<$bits>>,
                    y: impl Into<Aff<$bits>>, cin: impl Into<A1>) -> (Aff<$bits>, A1) {
                    add::<$bits, B, 0>(b, x.into(), y.into(), Some(cin.into()))
                }
            }
            scoped! {
                /// Return the low word and overflow bit of x + y.
                pub fn overflowing_add(b: &mut Builder, x: impl Into<Aff<$bits>>,
                    y: impl Into<Aff<$bits>>) -> (Aff<$bits>, A1) {
                    add::<$bits, B, 0>(b, x.into(), y.into(), None)
                }
            }
            scoped! {
                /// Return x + y modulo the word size.
                pub fn wrapping_add(b: &mut Builder, x: impl Into<Aff<$bits>>,
                    y: impl Into<Aff<$bits>>) -> Aff<$bits> {
                    wrapping::<$bits, B, 0>(b, x.into(), y.into())
                }
            }
            scoped! {
                /// Constrain x + y to fit. Overflow makes the witness unsatisfiable.
                pub fn checked_add(b: &mut Builder, x: impl Into<Aff<$bits>>,
                    y: impl Into<Aff<$bits>>) -> Aff<$bits> {
                    add::<$bits, B, 1>(b, x.into(), y.into(), None).0
                }
            }

            scoped! {
                /// Return the low word and borrow of x - y - bin.
                pub fn borrowing_sub(b: &mut Builder, x: impl Into<Aff<$bits>>,
                    y: impl Into<Aff<$bits>>, bin: impl Into<A1>) -> (Aff<$bits>, A1) {
                    sub::<$bits, B, 0>(b, x.into(), y.into(), Some(bin.into()))
                }
            }
            scoped! {
                pub fn overflowing_sub(b: &mut Builder, x: impl Into<Aff<$bits>>,
                    y: impl Into<Aff<$bits>>) -> (Aff<$bits>, A1) {
                    sub::<$bits, B, 0>(b, x.into(), y.into(), None)
                }
            }
            scoped! {
                pub fn wrapping_sub(b: &mut Builder, x: impl Into<Aff<$bits>>,
                    y: impl Into<Aff<$bits>>) -> Aff<$bits> {
                    wrapping::<$bits, B, 1>(b, x.into(), y.into())
                }
            }
            scoped! {
                /// Constrain x >= y, returning the difference.
                pub fn checked_sub(b: &mut Builder, x: impl Into<Aff<$bits>>,
                    y: impl Into<Aff<$bits>>) -> Aff<$bits> {
                    sub::<$bits, B, 1>(b, x.into(), y.into(), None).0
                }
            }

            /// Check x + y = sum without overflow or an extra witness.
            pub fn assert_add(b: &mut Builder, x: impl Into<Aff<$bits>>,
                y: impl Into<Aff<$bits>>, sum: impl Into<Aff<$bits>>) {
                const M: usize = $bits + 1;
                assert_sum::<$bits, B, M, { M.div_ceil(8) }>(b, x.into(), y.into(), sum.into())
            }

            pub fn assert_wrapping_add(b: &mut Builder, x: impl Into<Aff<$bits>>,
                y: impl Into<Aff<$bits>>, sum: impl Into<Aff<$bits>>) {
                assert_sum::<$bits, B, $bits, B>(b, x.into(), y.into(), sum.into())
            }

            /// Check x - y = difference without underflow or an extra witness.
            pub fn assert_sub(b: &mut Builder, x: impl Into<Aff<$bits>>,
                y: impl Into<Aff<$bits>>, difference: impl Into<Aff<$bits>>) {
                assert_add(b, difference, y, x)
            }

            pub fn assert_wrapping_sub(b: &mut Builder, x: impl Into<Aff<$bits>>,
                y: impl Into<Aff<$bits>>, difference: impl Into<Aff<$bits>>) {
                assert_wrapping_add(b, difference, y, x)
            }
        }
    )*};
}

unsigned!(
    u1 = 1,
    u2 = 2,
    u4 = 4,
    u8 = 8,
    u16 = 16,
    u21 = 21 {
        pub use super::super::{mul21 as mul, assert_mul21 as assert_mul};
    },
    u32 = 32,
    u48 = 48,
    u64 = 64,
    u128 = 128,
    u256 = 256
);
