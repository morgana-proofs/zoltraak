//! Base field arithmetic. Bit i encodes the coefficient of X^i in GF(2^64).

use crate::EXTENSION_BITS;
use crate::clean_dsl::{A64, Builder, buffer_op, scoped};

buffer_op! {
    fn gf64_mul_add_const<const SCALE: u64, const OFFSET: u64>(x: 64) -> 64 {
        use zoltraak_witness_runtime::K;
        let x = K(u64::from_le_bytes(x));
        (K(SCALE) * x + K(OFFSET)).0.to_le_bytes()
    }
}

/// Compute `SCALE * x + OFFSET` as a single affine operation. The coefficients
/// are part of the operation so probing the input bits sees the fixed multiplier.
pub fn mul_add_const<const SCALE: u64, const OFFSET: u64>(
    b: &mut Builder,
    x: impl Into<A64>,
) -> A64 {
    b.affine((x.into(),), gf64_mul_add_const::<SCALE, OFFSET>())
}

/// Multiply by a constant without allocating a witness or a field row.
pub fn mul_const<const SCALE: u64>(b: &mut Builder, x: impl Into<A64>) -> A64 {
    mul_add_const::<SCALE, 0>(b, x)
}

/// Addition of a fixed base field element is XOR on the coefficient bits.
pub fn add_const<const OFFSET: u64>(b: &mut Builder, x: impl Into<A64>) -> A64 {
    super::xor_const(b, x, OFFSET.to_le_bytes())
}

buffer_op! {
    fn gf64_embed<const N: usize, const BYTES: usize>(x: 64) -> {N; BYTES} {
        let mut coefficients = [0; BYTES];
        coefficients[..8].copy_from_slice(&x);
        coefficients
    }
}

scoped! {
    /// Constrain `x * y == product` in the base field. All three words already
    /// exist. Embedding them in the low coefficient costs one extension row.
    pub fn assert_mul(b: &mut Builder, x: impl Into<A64>, y: impl Into<A64>,
        product: impl Into<A64>) {
        let embed = gf64_embed::<EXTENSION_BITS, { EXTENSION_BITS / 8 }>();
        let [x, y, product] = [x.into(), y.into(), product.into()]
            .map(|word| b.affine((word,), embed));
        b.assert_f128_mult(x, y, product);
    }
}
