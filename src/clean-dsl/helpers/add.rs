//! Integer addition and subtraction with one word of witness and one AND row.
use super::{affine::xor_const, majority};
use crate::Result;
use crate::clean_dsl::{A1, Aff, AffineId, Builder, buffer_op};

// Process one machine word at a time, including a final partial word. The
// full sum XOR the inputs is the carry-in vector, including bit 64.
buffer_op! {
    fn add_word<const N: usize, const B: usize, const CARRIES: usize, const SUB: usize>(
        x: {N; B}, y: {N; B}, cin: 1
    ) -> {N; B} {
        let mut out = [0; B];
        let mut carry = cin[0] as u128;
        for (i, dst) in out.chunks_mut(8).enumerate() {
            let read = |word: &[u8]| {
                let mut bytes = [0; 8];
                bytes[..dst.len()].copy_from_slice(&word[i * 8..i * 8 + dst.len()]);
                u64::from_le_bytes(bytes) as u128
            };
            let (a, b) = (read(&x), read(&y));
            let sum = if SUB == 1 { a.wrapping_sub(b + carry) } else { a + b + carry };
            // Bit 64 is set on carry or, for a negative difference, borrow.
            carry = (sum >> 64) & 1;
            let word = if CARRIES == 1 { (a ^ b ^ sum) >> 1 } else { sum };
            dst.copy_from_slice(&word.to_le_bytes()[..dst.len()]);
        }
        out
    }
}

// With no carry output the result itself can be the entire witness.
pub(super) fn wrapping<const N: usize, const B: usize, const SUB: usize>(
    b: &mut Builder,
    x: Aff<N>,
    y: Aff<N>,
) -> Aff<N> {
    let zero = b.constant([0]);
    let value = b.static_advice((x, y, zero), add_word::<N, B, 0, SUB>());
    let result = b.to_wtns(value).into();
    let (a, sum) = if SUB == 1 { (result, x) } else { (x, result) };
    assert_sum::<N, B, N, B>(b, a, y, sum);
    result
}

// The supplied cin fixes the first incoming carry. Each outgoing carry
// fixes the next incoming one. The majority constraint checks them together.
buffer_op! {
    fn add_operands<const N: usize, const B: usize, const CHECKED: usize>(
        x: {N; B}, y: {N; B}, cin: 1, carries: {N; B}
    ) -> ({N; B}, {N; B}, {N; B}, 1) {
        let mut outgoing = carries;
        let top = (N - 1) % 8;
        if CHECKED != 0 {
            // Use zero for the last d, leaving the top witness bit unused.
            // Overflow then makes the final equation unsatisfiable.
            outgoing[B - 1] &= !(1 << top);
        }
        let mut incoming = [0; B];
        let mut sum = [0; B];
        let mut previous = cin[0] as u64;
        for (i, dst) in incoming.chunks_mut(8).enumerate() {
            let range = i * 8..i * 8 + dst.len();
            let read = |word: &[u8]| {
                let mut bytes = [0; 8];
                bytes[..dst.len()].copy_from_slice(&word[range.clone()]);
                u64::from_le_bytes(bytes)
            };
            let d = read(&outgoing);
            let c = (d << 1) | previous;
            previous = d >> 63;
            let s = read(&x) ^ read(&y) ^ c;
            dst.copy_from_slice(&c.to_le_bytes()[..dst.len()]);
            sum[range].copy_from_slice(&s.to_le_bytes()[..dst.len()]);
        }
        (incoming, outgoing, sum, [outgoing[B - 1] >> top])
    }
}

pub(super) fn add<const N: usize, const B: usize, const CHECKED: usize>(
    b: &mut Builder,
    x: Aff<N>,
    y: Aff<N>,
    cin: Option<A1>,
) -> (Aff<N>, A1) {
    let cin = cin.unwrap_or_else(|| b.constant([0]));
    let advice = b.static_advice((x, y, cin), add_word::<N, B, 1, 0>());
    let carries = b.to_wtns(advice);
    let (incoming, outgoing, sum, cout) =
        b.affine((x, y, cin, carries), add_operands::<N, B, CHECKED>());
    majority::assert_maj3::<N, B>(b, x, y, incoming, outgoing);
    (sum, cout)
}

// x - y - bin = !(!x + y + bin). The outgoing carry is the borrow.
pub(super) fn sub<const N: usize, const B: usize, const CHECKED: usize>(
    b: &mut Builder,
    x: Aff<N>,
    y: Aff<N>,
    bin: Option<A1>,
) -> (Aff<N>, A1) {
    let inverse = xor_const(b, x, [0xff; B]);
    let (sum, borrow) = add::<N, B, CHECKED>(b, inverse, y, bin);
    (xor_const(b, sum, [0xff; B]), borrow)
}

// For a supplied sum the carry-ins c = x ^ y ^ sum are already affine.
// Shift the majority relation up one bit to enforce c[0] = 0. Keeping
// bit N enforces no overflow. Dropping it checks addition modulo 2^N.
buffer_op! {
    fn sum_terms<const N: usize, const B: usize, const M: usize, const C: usize>(
        x: {N; B}, y: {N; B}, sum: {N; B}
    ) -> [{M; C}; 3] {
        let mut out = [[0; C]; 3];
        let mut previous = [0; 3];
        for i in 0..B {
            let c = x[i] ^ y[i] ^ sum[i];
            let terms = [x[i] ^ c, y[i] ^ c, c];
            for k in 0..3 {
                out[k][i] = (terms[k] << 1) | previous[k];
                previous[k] = terms[k] >> 7;
            }
            out[2][i] ^= c;
        }
        if C > B {
            for k in 0..3 { out[k][B] = previous[k]; }
        }
        out
    }
}

pub(super) fn assert_sum<const N: usize, const B: usize, const M: usize, const C: usize>(
    b: &mut Builder,
    x: Aff<N>,
    y: Aff<N>,
    sum: Aff<N>,
) {
    let [lhs, rhs, product] = b.affine((x, y, sum), sum_terms::<N, B, M, C>());
    b.assert_and(lhs, rhs, product);
}

// The macros supply B from a concrete bit width. Validate all untyped inputs
// before introducing a constant, an allocation or a scope in the graph.
impl Builder {
    pub(super) fn checked_aff<const N: usize>(&self, input: impl Into<AffineId>) -> Result<Aff<N>> {
        Self::check_width(N)?;
        let wire = input.into();
        self.scope.check(wire.scope)?;
        wire.typed()
    }

    #[doc(hidden)]
    pub fn try_wrapping_add<const N: usize, const B: usize>(
        &mut self,
        x: impl Into<AffineId>,
        y: impl Into<AffineId>,
    ) -> Result<AffineId> {
        let (x, y) = (self.checked_aff(x)?, self.checked_aff(y)?);
        Ok(self
            .scoped("wrapping_add", |b| wrapping::<N, B, 0>(b, x, y))
            .into())
    }

    #[doc(hidden)]
    pub fn try_add_words<const N: usize, const B: usize, const CHECKED: usize>(
        &mut self,
        name: &'static str,
        x: impl Into<AffineId>,
        y: impl Into<AffineId>,
        cin: Option<AffineId>,
    ) -> Result<(AffineId, AffineId)> {
        let (x, y) = (self.checked_aff(x)?, self.checked_aff(y)?);
        let cin = cin.map(|v| self.checked_aff(v)).transpose()?;
        let (sum, carry) = self.scoped(name, |b| add::<N, B, CHECKED>(b, x, y, cin));
        Ok((sum.into(), carry.into()))
    }
}

/// Add two untyped words and an incoming bit. Returns the low word and carry bit.
///
/// ```
/// use rcs::clean_dsl::{Builder, carrying_add};
/// let (mut b, input) = Builder::new(13);
/// let x = b.try_to_wtns(input)?;
/// let cin = b.try_constant(1, &[1])?;
/// let (sum, carry) = carrying_add!(b, 13, x, x, cin)?;
/// assert_eq!((sum.bits(), carry.bits()), (13, 1));
/// # Ok::<(), rcs::Error>(())
/// ```
#[macro_export]
macro_rules! carrying_add {
    ($b:expr, $n:expr, $x:expr, $y:expr, $cin:expr $(,)?) => {
        ($b).try_add_words::<{ $n }, { ($n as usize).div_ceil(8) }, 0>(
            "carrying_add",
            $x,
            $y,
            Some(($cin).into()),
        )
    };
}

/// Add two untyped words. Returns the low word and the overflow bit.
#[macro_export]
macro_rules! overflowing_add {
    ($b:expr, $n:expr, $x:expr, $y:expr $(,)?) => {
        ($b).try_add_words::<{ $n }, { ($n as usize).div_ceil(8) }, 0>(
            "overflowing_add",
            $x,
            $y,
            None,
        )
    };
}

/// Add two untyped words modulo 2^N.
#[macro_export]
macro_rules! wrapping_add {
    ($b:expr, $n:expr, $x:expr, $y:expr $(,)?) => {
        ($b).try_wrapping_add::<{ $n }, { ($n as usize).div_ceil(8) }>($x, $y)
    };
}

/// Add two untyped words and constrain the final carry to zero.
/// Overflow fails witness checking. The builder result reports invalid wires.
#[macro_export]
macro_rules! checked_add {
    ($b:expr, $n:expr, $x:expr, $y:expr $(,)?) => {
        ($b).try_add_words::<{ $n }, { ($n as usize).div_ceil(8) }, 1>("checked_add", $x, $y, None)
            .map(|(sum, _)| sum)
    };
}

#[cfg(test)]
mod tests {
    use super::{Builder, add_operands};
    use crate::Error;

    #[test]
    fn checks_untyped_wires_before_allocating() -> crate::Result<()> {
        let (mut b, input) = Builder::new(13);
        let x = b.try_to_wtns(input)?;
        let y = b.try_constant(13, &[1, 0])?;
        let other = Builder::new(0).0.try_constant(13, &[1, 0])?;
        let before = b.emit_rust()?;
        assert!(wrapping_add!(b, 0, x, y).is_err());
        assert!(overflowing_add!(b, 12, x, y).is_err());
        assert!(carrying_add!(b, 13, x, y, y).is_err());
        assert!(checked_add!(b, 13, x, other).is_err());
        assert_eq!(before, b.emit_rust()?);

        let (sum, carry) = overflowing_add!(b, 13, x, y)?;
        assert_eq!((sum.bits(), carry.bits()), (13, 1));
        b.try_send(sum)?;
        b.try_send(carry)?;
        let w = b.generate(&[0xff, 0xff])?;
        assert_eq!(w.l, [0u64, 1].map(u64::to_le_bytes).concat());
        b.description().check(&w)
    }

    #[test]
    fn checked_one_bit_addition() {
        let (mut b, input) = Builder::new(1);
        let x = b.to_wtns(input.typed::<1>().unwrap());
        let one = b.constant::<1>([1]);
        let sum = crate::clean_dsl::helpers::u1::checked_add(&mut b, x, one);
        b.send(sum);
        let d = b.description();
        let w = b.generate(&[0]).unwrap();
        assert_eq!(w.l[0], 1);
        d.check(&w).unwrap();
        assert!(matches!(
            d.check(&b.generate(&[1]).unwrap()),
            Err(Error::Statement("unsatisfied AND constraint"))
        ));
    }

    #[test]
    fn carry_propagates_through_a_wide_word() {
        let (mut b, input) = Builder::new(256);
        let x = b.to_wtns(input.typed::<256>().unwrap());
        let mut one = [0; 32];
        one[0] = 1;
        let one = b.constant::<256>(one);
        let (sum, overflow) = crate::clean_dsl::helpers::u256::overflowing_add(&mut b, x, one);
        b.send(sum);
        b.send(overflow);
        let w = b.generate(&[0xff; 32]).unwrap();
        assert_eq!(&w.l[..32], &[0; 32]);
        assert_eq!(&w.l[32..], &1u64.to_le_bytes());
        b.description().check(&w).unwrap();
    }

    #[test]
    fn exhaustive_three_bit_addition() {
        for x in 0..8 {
            for y in 0..8 {
                check_three_bits::<0>(x, y, 0);
                check_three_bits::<0>(x, y, 1);
                check_three_bits::<1>(x, y, 0);
            }
        }
    }

    fn check_three_bits<const CHECKED: usize>(x: u8, y: u8, cin: u8) {
        let (mut b, _) = Builder::new(0);
        let a = b.try_constant(3, &[x]).unwrap();
        let z = b.try_constant(3, &[y]).unwrap();
        if CHECKED == 1 {
            let sum = checked_add!(b, 3, a, z).unwrap();
            b.try_send(sum).unwrap();
        } else {
            let bit = b.try_constant(1, &[cin]).unwrap();
            let (sum, carry) = carrying_add!(b, 3, a, z, bit).unwrap();
            b.try_send(sum).unwrap();
            b.try_send(carry).unwrap();
        }
        let total = x + y + cin;
        let valid = CHECKED == 0 || total < 8;
        let d = b.description();
        let mut w = b.generate(&[]).unwrap();
        assert_eq!(w.l[0], total & 7);
        if CHECKED == 0 {
            assert_eq!(w.l[8], total >> 3);
        }
        assert_eq!(d.check(&w).is_ok(), valid);

        // Recompute every target for each proposed carry word so the AND
        // equations themselves must reject every incorrect assignment.
        let honest = w.w[0];
        let used = if CHECKED == 0 { 7 } else { 3 };
        for guess in 0..8 {
            let (incoming, outgoing, sum, carry) =
                (add_operands::<3, 1, CHECKED>().evaluate)(([x], [y], [cin], [guess]));
            w.w[0] = guess;
            w.a_prime[0] = (x ^ incoming[0]) & 7;
            w.b_prime[0] = (y ^ incoming[0]) & 7;
            w.c_prime[0] = (outgoing[0] ^ incoming[0]) & 7;
            w.l[0] = sum[0] & 7;
            if CHECKED == 0 {
                w.l[8] = carry[0];
            }
            if valid && guess & used == honest & used {
                d.check(&w).unwrap();
            } else {
                assert!(matches!(
                    d.check(&w),
                    Err(Error::Statement("unsatisfied AND constraint"))
                ));
            }
        }
    }
}
