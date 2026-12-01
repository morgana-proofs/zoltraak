//! Basis conversion used internally by the cross-field ring switch.

use crate::E;
use crate::transcript::{ONE, ZERO};
use flock_core::field::F128;

/// A root of x^128 + x^7 + x^2 + x + 1 in the LeanVM extension field.
/// Mapping the polynomial generator to this root defines the field isomorphism.
const ROOT: E = E::new(18291898673979204436, 9663444749980724379);

pub(super) fn convert(value: F128) -> E {
    static BASIS: std::sync::OnceLock<[E; 128]> = std::sync::OnceLock::new();
    let basis = BASIS.get_or_init(|| {
        let mut power = ONE;
        std::array::from_fn(|_| {
            let current = power;
            power *= ROOT;
            current
        })
    });
    let mut result = ZERO;
    for (limb, offset) in [(value.lo, 0), (value.hi, 64)] {
        let mut remaining = limb;
        while remaining != 0 {
            let bit = remaining.trailing_zeros() as usize;
            result += basis[offset + bit];
            remaining &= remaining - 1;
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn polynomial_basis_map_preserves_field_operations() {
        let mut power = ONE;
        let mut polynomial = ZERO;
        for degree in 0..=128 {
            if [0, 1, 2, 7, 128].contains(&degree) {
                polynomial += power;
            }
            power *= ROOT;
        }
        assert_eq!(polynomial, ZERO);
        for (a, b) in [
            (
                F128::new(0x123456789abcdef, 0xfedcba987654321),
                F128::new(0xdeadbeef, 0xabcdef),
            ),
            (F128::new(0, 1), F128::new(u64::MAX, u64::MAX)),
        ] {
            assert_eq!(convert(a + b), convert(a) + convert(b));
            assert_eq!(convert(a * b), convert(a) * convert(b));
        }
    }
}
