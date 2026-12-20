//! Fixed-width field products and single-value permutation ports.

use super::{Aff, AffineId, Builder, Domain, Step, TerminalId, Tgt};
use crate::{EXTENSION_BITS, Result};

/// Sends contribute to L and receives contribute to R.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Send,
    Receive,
}

impl Builder {
    /// Record one field row `a * b == c` over existing affine values. Each is
    /// encoded as little-endian base field limbs, low coefficient first.
    ///
    /// ```compile_fail
    /// use rcs::clean_dsl::*;
    /// fn wrong_width(b: &mut Builder, x: A64, y: A128, z: A128) {
    ///     b.assert_f128_mult(x, y, z);
    /// }
    /// ```
    pub fn assert_f128_mult(
        &mut self,
        a: impl Into<Aff<EXTENSION_BITS>>,
        b: impl Into<Aff<EXTENSION_BITS>>,
        c: impl Into<Aff<EXTENSION_BITS>>,
    ) {
        self.try_assert_f128_mult(a.into(), b.into(), c.into())
            .unwrap();
    }

    pub fn try_assert_f128_mult(
        &mut self,
        a: impl Into<AffineId>,
        b: impl Into<AffineId>,
        c: impl Into<AffineId>,
    ) -> Result<()> {
        let operands = [a.into(), b.into(), c.into()];
        for wire in operands {
            self.scope.check(wire.scope)?;
            wire.typed::<EXTENSION_BITS>()?;
        }
        self.steps.push(Step::F128Mult {
            slot: self.alloc.add(Domain::Field, EXTENSION_BITS),
            offsets: operands.map(|w| w.offset),
        });
        Ok(())
    }

    /// Append one target to L. Matching across components is external.
    ///
    /// ```compile_fail
    /// use rcs::clean_dsl::*;
    /// fn private_input(b: &mut Builder, x: V64) {
    ///     b.send(x);
    /// }
    /// ```
    pub fn send<const N: usize>(&mut self, value: impl Into<Tgt<N>>) {
        self.try_send(value.into()).unwrap()
    }

    pub fn try_send(&mut self, value: impl Into<TerminalId>) -> Result<()> {
        self.port(Direction::Send, value.into())
    }

    /// Append one target to R. This records an existing value.
    pub fn receive<const N: usize>(&mut self, value: impl Into<Tgt<N>>) {
        self.try_receive(value.into()).unwrap()
    }

    pub fn try_receive(&mut self, value: impl Into<TerminalId>) -> Result<()> {
        self.port(Direction::Receive, value.into())
    }

    fn port(&mut self, direction: Direction, target: TerminalId) -> Result<()> {
        self.scope.check(target.scope)?;
        Self::check_width(target.bits)?;
        let domain = match direction {
            Direction::Send => Domain::Send,
            Direction::Receive => Domain::Receive,
        };
        let slot = self.alloc.add(domain, target.bits);
        self.steps.push(Step::Port {
            slot,
            direction,
            target,
        });
        Ok(())
    }
}
