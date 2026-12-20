//! Bitwise AND. The builder methods also support dynamically sized wires.
use crate::Result;
use crate::clean_dsl::{Aff, AffineId, Builder, Src, Step, Tgt, ValueId, Wire, WitnessId};

pub fn and<const N: usize>(b: &mut Builder, x: impl Into<Aff<N>>, y: impl Into<Aff<N>>) -> Src<N> {
    b.and(x, y)
}

pub fn assert_and<const N: usize>(
    b: &mut Builder,
    x: impl Into<Tgt<N>>,
    y: impl Into<Tgt<N>>,
    product: impl Into<Tgt<N>>,
) {
    b.assert_and(x, y, product)
}

impl Builder {
    pub fn try_and(&mut self, a: impl Into<AffineId>, b: impl Into<AffineId>) -> Result<WitnessId> {
        let (a, b) = (a.into(), b.into());
        self.scope.check(a.scope)?;
        self.scope.check(b.scope)?;
        let bits = a.bits;
        if bits != b.bits {
            return Err(crate::Error::Description(
                "AND operand widths differ".into(),
            ));
        }
        Self::check_width(bits)?;
        let product = ValueId::at(self.bytes, bits, self.scope);
        let bytes = product.bytes();
        Self::end(self.bytes, 2 * bytes)?;
        self.steps.push(Step::AndAdvice {
            operands: [a.offset, b.offset],
            offset: self.bytes,
            bytes,
        });
        self.bytes += bytes;
        let c = self.try_to_wtns(product)?;
        self.try_assert_and(a, b, c)?;
        Ok(c)
    }

    pub fn and<const N: usize>(&mut self, a: impl Into<Aff<N>>, b: impl Into<Aff<N>>) -> Src<N> {
        self.try_and(a.into(), b.into())
            .and_then(Wire::typed)
            .unwrap()
    }
}
