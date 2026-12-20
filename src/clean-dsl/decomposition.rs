//! Dyadic partitions are relative to the start of a witness or terminal.
//! The first child always contains the least significant bits.

use super::{Builder, Src, Step, TerminalId, Tgt, Wire, WitnessId};
use crate::{Error, Result};

const fn partition(bits: &[usize]) -> std::result::Result<usize, &'static str> {
    let mut total = 0usize;
    let mut i = 0;
    while i < bits.len() {
        let n = bits[i];
        if !n.is_power_of_two() {
            return Err("expected a power-of-two bit block");
        }
        if !total.is_multiple_of(n) {
            return Err("misaligned block");
        }
        let Some(end) = total.checked_add(n) else {
            return Err("partition too large");
        };
        total = end;
        i += 1;
    }
    if !total.is_power_of_two() {
        return Err("incomplete partition");
    }
    Ok(total)
}

#[doc(hidden)]
pub const fn partition_bits(bits: &[usize]) -> usize {
    match partition(bits) {
        Ok(n) => n,
        Err(message) => panic!("{}", message),
    }
}

/// Partition a witness into aligned views. Lengths are in bits, low end first.
///
/// ```
/// use rcs::clean_dsl::*;
/// fn layout(b: &mut Builder, word: W256) -> T256 {
///     let (x, y, z) = split_witness!(b, word, [64, 64, 128]);
///     join_terminal!(b, [64 => x, 64 => y, 128 => z])
/// }
/// ```
///
/// ```compile_fail,E0080
/// use rcs::clean_dsl::*;
/// fn incomplete(b: &mut Builder, w: W256) {
///     let _ = split_witness!(b, w, [64, 128]);
/// }
/// ```
#[macro_export]
macro_rules! split_witness {
    ($builder:expr, $source:expr, [$($bits:expr),+ $(,)?]) => {{
        let source: $crate::clean_dsl::Src<{
            $crate::clean_dsl::partition_bits(&[$($bits),+])
        }> = $source;
        let mut parts = ($builder).split_parts(source, &[$($bits),+]).unwrap().into_iter();
        ($($crate::clean_dsl::Src::<{ $bits }>::try_from(parts.next().unwrap()).unwrap(),)+)
    }};
}

/// Assemble low-to-high terminal parts. Each bit length checks the corresponding
/// operand and their sum determines the terminal width.
///
/// ```compile_fail,E0080
/// use rcs::clean_dsl::*;
/// fn misaligned(b: &mut Builder, a: A64, m: A128) -> T256 {
///     join_terminal!(b, [64 => a, 128 => m, 64 => a])
/// }
/// ```
#[macro_export]
macro_rules! join_terminal {
    ($builder:expr, [$($bits:expr => $part:expr),+ $(,)?]) => {{
        let parts = [$($crate::clean_dsl::TerminalId::from(
            ::core::convert::Into::<$crate::clean_dsl::Tgt<{ $bits }>>::into($part)
        )),+];
        ($builder).join_parts(&parts).unwrap().typed::<{
            $crate::clean_dsl::partition_bits(&[$($bits),+])
        }>().unwrap()
    }};
}

impl Builder {
    /// A view of each half of the same witness. No new entries in w.
    pub fn split_witness<const N: usize, const H: usize>(&mut self, w: Src<N>) -> (Src<H>, Src<H>) {
        const {
            assert!(N.is_power_of_two() && N == 2 * H);
        }
        let (lo, hi) = self.try_split_witness(w).unwrap();
        (lo.typed().unwrap(), hi.typed().unwrap())
    }

    pub fn try_split_witness(&mut self, w: impl Into<WitnessId>) -> Result<(WitnessId, WitnessId)> {
        let w = w.into();
        self.scope.check(w.scope)?;
        if w.bits < 2 || !w.bits.is_power_of_two() {
            return Err(Error::Description(
                "splitting requires a power-of-two width of at least two bits".into(),
            ));
        }
        let h = w.bits / 2;
        // Smaller halves need distinct machine registers even within one byte.
        let output = if h < 8 {
            let offset = self.bytes;
            self.bytes = Self::end(offset, 2)?;
            offset
        } else {
            w.offset
        };
        self.steps.push(Step::Split { source: w, output });
        Ok((
            Wire::at(output, h, self.scope),
            Wire::at(output + h.div_ceil(8), h, self.scope),
        ))
    }

    /// Join two equal halves, preserving their boundary for matrix lowering.
    pub fn join_terminal<const H: usize, const N: usize>(
        &mut self,
        lo: impl Into<Tgt<H>>,
        hi: impl Into<Tgt<H>>,
    ) -> Tgt<N> {
        const {
            assert!(N.is_power_of_two() && N == 2 * H);
        }
        self.try_join_terminal(lo.into(), hi.into())
            .and_then(Wire::typed)
            .unwrap()
    }

    pub fn try_join_terminal(
        &mut self,
        lo: impl Into<TerminalId>,
        hi: impl Into<TerminalId>,
    ) -> Result<TerminalId> {
        let (lo, hi) = (lo.into(), hi.into());
        self.scope.check(lo.scope)?;
        self.scope.check(hi.scope)?;
        if !lo.bits.is_power_of_two() || lo.bits != hi.bits {
            return Err(Error::Description(
                "expected equal power-of-two halves".into(),
            ));
        }
        let offset = self.bytes;
        let bits = lo
            .bits
            .checked_mul(2)
            .ok_or_else(|| Error::Description("terminal too wide".into()))?;
        self.bytes = Self::end(offset, bits.div_ceil(8))?;
        self.steps.push(Step::Join {
            halves: [lo.offset, hi.offset],
            offset,
            bits,
        });
        Ok(Wire::at(offset, bits, self.scope))
    }

    /// Split according to a build-time list of bit lengths, low end first.
    pub fn split_parts(
        &mut self,
        w: impl Into<WitnessId>,
        bits: &[usize],
    ) -> Result<Vec<WitnessId>> {
        let w = w.into();
        self.scope.check(w.scope)?;
        if partition(bits).map_err(|msg| Error::Description(msg.into()))? != w.bits {
            return Err(Error::Description(
                "partition does not cover witness".into(),
            ));
        }
        let mut stack = vec![w];
        let mut parts = Vec::with_capacity(bits.len());
        for &width in bits {
            let mut part = stack.pop().unwrap();
            while part.bits > width {
                let (lo, hi) = self.try_split_witness(part)?;
                stack.push(hi);
                part = lo;
            }
            parts.push(part);
        }
        Ok(parts)
    }

    /// Validate the full layout before recording any joins.
    pub fn join_parts(&mut self, parts: &[TerminalId]) -> Result<TerminalId> {
        let mut bits = Vec::with_capacity(parts.len());
        for p in parts {
            self.scope.check(p.scope)?;
            bits.push(p.bits);
        }
        partition(&bits).map_err(|msg| Error::Description(msg.into()))?;
        let mut stack: Vec<TerminalId> = Vec::new();
        for mut part in parts.iter().copied() {
            while stack.last().is_some_and(|p| p.bits == part.bits) {
                part = self.try_join_terminal(stack.pop().unwrap(), part)?;
            }
            stack.push(part);
        }
        Ok(stack[0])
    }
}

// Sub-byte halves occupy separate registers in both evaluation and checking.
pub(super) fn split_byte(x: u8, bits: usize) -> [u8; 2] {
    let h = bits / 2;
    [x & ((1 << h) - 1), x >> h]
}

pub(super) fn join_byte(lo: u8, hi: u8, bits: usize) -> u8 {
    lo | (hi << (bits / 2))
}
