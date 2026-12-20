//! Bitwise majority. The assertion works on any four words of equal width.

use crate::Result;
use crate::clean_dsl::{A1, Aff, AffineId, Builder, Src, WitnessId, buffer_op};

buffer_op! {
    fn maj3_value<const N: usize, const B: usize>(
        x: {N; B}, y: {N; B}, z: {N; B}
    ) -> {N; B} {
        if B <= 8 {
            let read = |word: [u8; B]| {
                let mut bytes = [0; 8];
                bytes[..B].copy_from_slice(&word);
                u64::from_le_bytes(bytes)
            };
            let (x, y, z) = (read(x), read(y), read(z));
            let result = (x & y) ^ ((x ^ y) & z);
            return std::array::from_fn(|i| result.to_le_bytes()[i]);
        }
        std::array::from_fn(|i| (x[i] & y[i]) ^ ((x[i] ^ y[i]) & z[i]))
    }
}

// (x ^ z) & (y ^ z) = majority(x, y, z) ^ z.
buffer_op! {
    fn maj3_operands<const N: usize, const B: usize>(
        x: {N; B}, y: {N; B}, z: {N; B}, result: {N; B}
    ) -> [{N; B}; 3] {
        // Keep the three results independent so a caller using just the
        // shifted word can discard the entire constraint calculation.
        [
            std::array::from_fn(|i| x[i] ^ z[i]),
            std::array::from_fn(|i| y[i] ^ z[i]),
            std::array::from_fn(|i| result[i] ^ z[i]),
        ]
    }
}

pub(super) fn assert_maj3<const N: usize, const B: usize>(
    b: &mut Builder,
    x: Aff<N>,
    y: Aff<N>,
    z: Aff<N>,
    result: Aff<N>,
) {
    let [left, right, product] = b.affine((x, y, z, result), maj3_operands::<N, B>());
    b.assert_and(left, right, product);
}

pub(super) fn maj3<const N: usize, const B: usize>(
    b: &mut Builder,
    x: Aff<N>,
    y: Aff<N>,
    z: Aff<N>,
) -> Src<N> {
    let proposed = b.static_advice((x, y, z), maj3_value::<N, B>());
    let result = b.to_wtns(proposed);
    assert_maj3::<N, B>(b, x, y, z, result.into());
    result
}

impl Builder {
    #[doc(hidden)]
    pub fn try_assert_maj3<const N: usize, const B: usize>(
        &mut self,
        x: impl Into<AffineId>,
        y: impl Into<AffineId>,
        z: impl Into<AffineId>,
        result: impl Into<AffineId>,
    ) -> Result<()> {
        let (x, y, z) = (
            self.checked_aff(x)?,
            self.checked_aff(y)?,
            self.checked_aff(z)?,
        );
        let result = self.checked_aff(result)?;
        assert_maj3::<N, B>(self, x, y, z, result);
        Ok(())
    }

    #[doc(hidden)]
    pub fn try_maj3<const N: usize, const B: usize>(
        &mut self,
        x: impl Into<AffineId>,
        y: impl Into<AffineId>,
        z: impl Into<AffineId>,
    ) -> Result<WitnessId> {
        let (x, y, z) = (
            self.checked_aff(x)?,
            self.checked_aff(y)?,
            self.checked_aff(z)?,
        );
        Ok(maj3::<N, B>(self, x, y, z).into())
    }
}

/// Compute and constrain the bitwise majority of three untyped words.
#[macro_export]
macro_rules! maj3 {
    ($b:expr, $n:expr, $x:expr, $y:expr, $z:expr $(,)?) => {
        ($b).try_maj3::<{ $n }, { ($n as usize).div_ceil(8) }>($x, $y, $z)
    };
}

/// Check an existing majority word with one AND row and no new witness.
#[macro_export]
macro_rules! assert_maj3 {
    ($b:expr, $n:expr, $x:expr, $y:expr, $z:expr, $result:expr $(,)?) => {
        ($b).try_assert_maj3::<{ $n }, { ($n as usize).div_ceil(8) }>($x, $y, $z, $result)
    };
}

// Double each bit, then take its neighbor with a one at the low boundary.
// For a mask of k low ones these words have 2k and 2k+1 low ones. They
// agree everywhere except the boundary, where the control bit breaks the tie.
buffer_op! {
    fn mask_neighbors<const H: usize, const HB: usize, const N: usize, const B: usize>(
        mask: {H; HB}, bit: 1
    ) -> [{N; B}; 3] {
        let doubled: [u8; B] = std::array::from_fn(|i| {
            // Spread one nibble into the even bits of each output byte.
            let x = (mask[i / 2] >> (4 * (i % 2))) & 0x0f;
            let x = (x | (x << 2)) & 0x33;
            let x = (x | (x << 1)) & 0x55;
            x | (x << 1)
        });
        let mut previous = 1;
        let neighbor = doubled.map(|byte| {
            let next = (byte << 1) | previous;
            previous = byte >> 7;
            next
        });
        [doubled, neighbor, [0u8.wrapping_sub(bit[0]); B]]
    }
}

pub(super) fn assert_mask_double<
    const H: usize,
    const HB: usize,
    const N: usize,
    const B: usize,
>(
    b: &mut Builder,
    mask: Aff<H>,
    bit: A1,
    result: Aff<N>,
) {
    const { assert!(N == 2 * H) }
    let [x, y, z] = b.affine((mask, bit), mask_neighbors::<H, HB, N, B>());
    assert_maj3::<N, B>(b, x, y, z, result);
}
