//! Unsigned arithmetic, bit operations and [base field helpers](gf64).
//!
//! Pick a width for the common operations, e.g. [u21::xor], [u21::shl_const],
//! [u21::shl] or [u21::wrapping_sub]. Variable shifts through 64 bits take a
//! count of the same width and return zero for an oversized count. [lsh64]
//! and [rsh64] take six-bit counts. [mul21] gives the full 42-bit product.
//! Use `zext!(b, 21 => 64, x)` or `sext!(b, 21 => 64, x)` to widen a word.
//!
//! [u32::maj3] computes a word of majority bits. [u32::assert_maj3] checks
//! an existing result. Both addition and [lsh64] reuse the assertion.
//!
//! Wrapping arithmetic witnesses the result. Checked and carry forms witness
//! one word of carries or borrows. Each uses one AND row.
//! [u32::assert_add] and [u32::assert_sub]
//! check a supplied result without allocating a witness.
//!
//! The macros take a constant bit width and check the wires at build time.
//! The typed wrappers below infer the wire types from the selected module.
//! `checked_add` enforces a zero final carry when the witness is checked.
//!
//! ```
//! use rcs::clean_dsl::{helpers, A32, Builder, W32};
//! fn add_limbs(b: &mut Builder, x: [W32; 2], y: [W32; 2]) -> [A32; 2] {
//!     let (lo, carry) = helpers::u32::overflowing_add(b, x[0], y[0]);
//!     let (hi, _) = helpers::u32::carrying_add(b, x[1], y[1], carry);
//!     [lo, hi]
//! }
//! ```

mod add;
mod affine;
mod and;
pub mod gf64;
mod majority;
mod mul;
mod shift;
mod typed;

pub use affine::{sext, shl_const, shr_const, xor, xor_const, zext};
pub use and::{and, assert_and};
pub use gf64::{add_const, assert_mul as assert_gf64_mul, mul_add_const, mul_const};
pub use mul::{assert_mul21, mul21};
pub use shift::{lsh64, rsh64};
pub use typed::{u1, u2, u4, u8, u16, u21, u32, u48, u64, u128, u256};

pub use crate::{
    assert_maj3, carrying_add, checked_add, maj3, overflowing_add, sext, wrapping_add, zext,
};
