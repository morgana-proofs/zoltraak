//! One checked component graph for native evaluation, Rust emission and
//! description. Private values (V), witness views (W), affine operands (A)
//! and constraint terminals (T) have distinct roles.
//!
//! [Wire] stores its width in bits at component build time. [Val], [Src],
//! [Aff] and [Tgt] add a checked Rust width over the same graph. Registers use
//! whole bytes. The evaluator and emitted code clear unused high bits on input,
//! constants and operation results before passing them to the next operation.
//!
//! [scoped!] groups a helper's allocations recursively. Physical buffer order
//! can differ from declaration order, including at the component root. Use
//! [Layout::parts] with an instruction's slot to locate its bits. Register
//! offsets address temporary bytes only. [Description::vspark] builds the
//! shared linear maps from these physical witness bits to the eight targets.
//!
//! ```
//! use rcs::clean_dsl::*;
//! fn build(bytes: usize) -> rcs::Result<Builder> {
//!     let (mut b, input) = Builder::new(bytes * 8);
//!     let word = b.try_to_wtns(input)?;
//!     let (lo, hi) = b.try_split_witness(word)?;
//!     if lo.bytes() == 8 {
//!         let lo: W64 = lo.try_into()?;
//!         b.and(lo, lo);
//!     }
//!     b.try_and(lo, hi)?;
//!     Ok(b)
//! }
//! # build(16).unwrap();
//! ```

mod decomposition;
mod description;
mod emit;
pub mod helpers;
mod layout;
mod operation;
mod targets;
mod usage_examples;
mod vspark;
mod wires;
use crate::{EXTENSION_BITS, Error, Result};
pub use crate::{
    assert_maj3, buffer_op, carrying_add, checked_add, join_terminal, maj3, overflowing_add,
    scoped, sext, split_witness, wrapping_add, zext,
};
#[doc(hidden)]
pub use decomposition::partition_bits;
pub use description::{AffineMap, Description, Instruction};
pub use layout::{Bag, Domain, Layout, Part};
#[doc(hidden)]
pub use operation::{BitBuffer, Native};
pub use operation::{Buffers, IntoWires, Operation, Shape};
pub use targets::Direction;
pub use vspark::{Matrix, Target, Term, VSpark};
pub use wires::*;

#[cfg(test)]
mod tests;

/// A single input of INPUT bits, stored in `INPUT.div_ceil(8)` bytes.
/// Bits are numbered from the least significant bit of byte zero.
pub trait Component<const INPUT: usize> {
    fn build(&self, b: &mut Builder, input: Val<INPUT>);

    fn compile(&self) -> Program<INPUT> {
        let (mut b, input) = Builder::new(INPUT);
        self.build(&mut b, input.typed().unwrap());
        Program(b)
    }

    fn generate<const B: usize>(&self, input: [u8; B]) -> Witness {
        self.compile().generate(input)
    }

    fn description(&self) -> Description {
        self.compile().description()
    }

    fn emit_rust(&self) -> Result<String> {
        self.compile().emit_rust()
    }
}

pub struct Program<const INPUT: usize>(Builder);

pub struct Builder {
    scope: Scope,
    input_bits: usize,
    bytes: usize,
    steps: Vec<Step>,
    alloc: layout::Allocator,
}

enum Step {
    Witness {
        slot: usize,
        value: ValueId,
        offset: usize,
    },
    Constant {
        wire: AffineId,
        bytes: Vec<u8>,
    },
    Call {
        affine: bool,
        call: Box<dyn operation::Call>,
    },
    Split {
        source: WitnessId,
        output: usize,
    },
    Join {
        halves: [usize; 2],
        offset: usize,
        bits: usize,
    },
    AndAdvice {
        operands: [usize; 2],
        offset: usize,
        bytes: usize,
    },
    And {
        slot: usize,
        offsets: [usize; 3],
        bits: usize,
    },
    F128Mult {
        slot: usize,
        offsets: [usize; 3],
    },
    Port {
        slot: usize,
        direction: Direction,
        target: TerminalId,
    },
}

impl Builder {
    // The interpreter stores every register in one contiguous byte buffer.
    fn end(offset: usize, bytes: usize) -> Result<usize> {
        offset
            .checked_add(bytes)
            .filter(|&n| n <= usize::MAX / 8)
            .ok_or_else(|| Error::Description("component exceeds addressable memory".into()))
    }

    /// Start a component with a single input of the given bit width.
    pub fn new(input_bits: usize) -> (Self, ValueId) {
        let scope = Scope::fresh();
        let builder = Self {
            scope,
            input_bits,
            bytes: input_bits.div_ceil(8),
            steps: Vec::new(),
            alloc: layout::Allocator::default(),
        };
        (builder, Wire::at(0, input_bits, scope))
    }

    fn check_width(bits: usize) -> Result<()> {
        if bits == 0 {
            return Err(Error::Description("empty witness or target".into()));
        }
        Ok(())
    }

    /// Check a logical bit count at build time. Storage follows [Self::to_wtns].
    pub fn new_witness(&mut self, bits: usize, value: impl Into<ValueId>) -> Result<WitnessId> {
        let value = value.into();
        self.scope.check(value.scope)?;
        if bits != value.bits {
            return Err(Error::Description(format!(
                "expected {bits} witness bits, got {}",
                value.bits
            )));
        }
        Self::check_width(bits)?;
        let offset = self.bytes;
        self.bytes = Self::end(offset, value.bytes())?;
        let slot = self.alloc.add(Domain::Witness, bits);
        self.steps.push(Step::Witness {
            slot,
            value,
            offset,
        });
        Ok(Wire::at(offset, bits, self.scope))
    }

    /// Infer the logical bit count from a build-time wire.
    pub fn try_to_wtns(&mut self, value: impl Into<ValueId>) -> Result<WitnessId> {
        let value = value.into();
        self.new_witness(value.bits, value)
    }

    /// Allocate an N-bit source. The default pads short witnesses to eight
    /// bytes and partitions larger ones into descending powers of two.
    /// Operations always see `N.div_ceil(8)` bytes.
    ///
    /// ```
    /// use rcs::clean_dsl::*;
    /// let (mut b, input) = Builder::new(48);
    /// let value = input.typed::<48>()?;
    /// let x = b.to_wtns(value);
    /// let y = b.to_wtns(value);
    /// b.assert_and(x, y, x);
    /// let witness = b.generate(&[1; 6])?;
    /// assert_eq!(witness.w.len(), 16);
    /// assert_eq!(witness.b_prime.len(), 8);
    /// # Ok::<(), rcs::Error>(())
    /// ```
    pub fn to_wtns<const N: usize>(&mut self, value: impl Into<Val<N>>) -> Src<N> {
        self.try_to_wtns(value.into())
            .and_then(Wire::typed)
            .unwrap()
    }

    pub fn try_constant(&mut self, bits: usize, value: &[u8]) -> Result<AffineId> {
        if value.len() != bits.div_ceil(8) {
            return Err(Error::Description("wrong constant buffer length".into()));
        }
        let wire = AffineId::at(self.bytes, bits, self.scope);
        self.bytes = Self::end(self.bytes, value.len())?;
        let mut bytes = value.to_vec();
        mask_high(&mut bytes, bits);
        self.steps.push(Step::Constant { wire, bytes });
        Ok(wire)
    }

    pub fn constant<const N: usize>(&mut self, bytes: impl AsRef<[u8]>) -> Aff<N> {
        self.try_constant(N, bytes.as_ref())
            .and_then(Wire::typed)
            .unwrap()
    }

    // At the boundary to buffer_op!, check the ordered wires against the
    // fixed Rust signature before reserving any outputs.
    fn call<K: Role, I: Shape, O: Shape>(
        &mut self,
        args: &[Wire<K>],
        op: Operation<I, O>,
        affine: bool,
    ) -> Result<O::With<Registers<K>>> {
        let mut inputs = Vec::with_capacity(args.len());
        let mut iter = args.iter();
        let args = I::bind(&mut |_| {
            let &wire = iter
                .next()
                .ok_or_else(|| Error::Description("missing operation input".into()))?;
            self.scope.check(wire.scope)?;
            inputs.push(wire.range());
            Ok(wire)
        })?;
        if iter.next().is_some() {
            return Err(Error::Description("extra operation input".into()));
        }
        let mut outputs = Vec::new();
        let mut next = self.bytes;
        let result = O::bind(&mut |bits| {
            let wire = Wire::at(next, bits, self.scope);
            next = Self::end(next, wire.bytes())?;
            outputs.push(wire.range());
            Ok(wire)
        })?;
        self.bytes = next;
        let call = Box::new(operation::Applied::<K, I, O> {
            args,
            op,
            result,
            inputs,
            outputs,
        });
        self.steps.push(Step::Call { affine, call });
        Ok(result)
    }

    /// Inputs and outputs follow buffer order, flattening nested arrays and tuples.
    /// The caller guarantees the operation is affine.
    pub fn try_affine<I: Shape, O: Shape>(
        &mut self,
        args: &[AffineId],
        op: Operation<I, O>,
    ) -> Result<Vec<AffineId>> {
        let result = self.call(args, op, true)?;
        let mut wires = Vec::new();
        O::flatten(result, &mut wires);
        Ok(wires)
    }

    pub fn try_static_advice<I: Shape, O: Shape>(
        &mut self,
        args: &[ValueId],
        op: Operation<I, O>,
    ) -> Result<Vec<ValueId>> {
        let result = self.call(args, op, false)?;
        let mut wires = Vec::new();
        O::flatten(result, &mut wires);
        Ok(wires)
    }

    /// Accepts witnesses and affine expressions. The caller guarantees the
    /// operation is affine over the bits.
    ///
    /// A terminal cannot feed another affine operation.
    /// ```compile_fail,E0271
    /// use rcs::clean_dsl::*;
    /// buffer_op! { fn copy(x: [u8; 1]) -> [u8; 1] { x } }
    /// fn invalid(b: &mut Builder, t: T8) {
    ///     b.affine((t,), copy());
    /// }
    /// ```
    pub fn affine<I: Shape, O: Shape>(
        &mut self,
        args: impl IntoWires<I::With<Registers<Affine>>>,
        op: Operation<I, O>,
    ) -> O::With<Registers<Affine>> {
        let mut wires = Vec::new();
        I::flatten::<Affine>(args.into_wires(), &mut wires);
        self.call(&wires, op, true).unwrap()
    }

    /// Accepts private values, witnesses and affine expressions.
    pub fn static_advice<I: Shape, O: Shape>(
        &mut self,
        args: impl IntoWires<I::With<Registers<Value>>>,
        op: Operation<I, O>,
    ) -> O::With<Registers<Value>> {
        let mut wires = Vec::new();
        I::flatten::<Value>(args.into_wires(), &mut wires);
        self.call(&wires, op, false).unwrap()
    }

    /// Constrain `a & b == c`. Each operand can be a witness, affine expression
    /// or terminal of the same width. All three use the layout of [Self::to_wtns].
    ///
    /// Private advice must be allocated as a witness before it can be constrained.
    /// ```compile_fail,E0277
    /// use rcs::clean_dsl::*;
    /// fn invalid(b: &mut Builder, x: W8, y: A8, result: V8) {
    ///     b.assert_and(x, y, result);
    /// }
    /// ```
    pub fn assert_and<const N: usize>(
        &mut self,
        a: impl Into<Tgt<N>>,
        b: impl Into<Tgt<N>>,
        c: impl Into<Tgt<N>>,
    ) {
        self.try_assert_and(a.into(), b.into(), c.into()).unwrap()
    }

    pub fn try_assert_and(
        &mut self,
        a: impl Into<TerminalId>,
        b: impl Into<TerminalId>,
        c: impl Into<TerminalId>,
    ) -> Result<()> {
        let operands = [a.into(), b.into(), c.into()];
        let bits = operands[0].bits;
        for wire in operands {
            self.scope.check(wire.scope)?;
            if wire.bits != bits {
                return Err(Error::Description("AND operand widths differ".into()));
            }
        }
        Self::check_width(bits)?;
        self.steps.push(Step::And {
            slot: self.alloc.add(Domain::And, bits),
            offsets: operands.map(|w| w.offset),
            bits,
        });
        Ok(())
    }
}

// Keep register slack zero so it cannot become an undeclared input to a later op.
fn mask_high(bytes: &mut [u8], bits: usize) {
    if !bits.is_multiple_of(8) {
        bytes[bits / 8] &= (1 << (bits % 8)) - 1;
    }
}

// Witnesses and targets have a minimum allocation of one base-field word.
fn cell_bits(bits: usize) -> usize {
    bits.max(64)
}

/// Buffers in [Layout] order, low bit first within each channel.
/// Unused bits at the end of a channel are zero.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Witness {
    pub w: Vec<u8>,
    pub a: Vec<u8>,
    pub b: Vec<u8>,
    pub c: Vec<u8>,
    pub a_prime: Vec<u8>,
    pub b_prime: Vec<u8>,
    pub c_prime: Vec<u8>,
    /// Sends in physical order.
    pub l: Vec<u8>,
    /// Receives in physical order.
    pub r: Vec<u8>,
}

impl Witness {
    /// Same order as the emitted witness function.
    pub fn into_buffers(self) -> [Vec<u8>; 9] {
        [
            self.w,
            self.a,
            self.b,
            self.c,
            self.a_prime,
            self.b_prime,
            self.c_prime,
            self.l,
            self.r,
        ]
    }
}

impl<const INPUT: usize> Program<INPUT> {
    pub fn generate<const B: usize>(&self, input: [u8; B]) -> Witness {
        const { assert!(B == INPUT.div_ceil(8)) }
        self.0.generate(&input).unwrap()
    }

    pub fn emit_rust(&self) -> Result<String> {
        self.0.emit_rust()
    }

    pub fn description(&self) -> Description {
        self.0.description()
    }
}

impl Builder {
    pub fn generate(&self, input: &[u8]) -> Result<Witness> {
        if input.len() != self.input_bits.div_ceil(8) {
            return Err(Error::Statement("wrong component input width"));
        }
        let mut data = Vec::with_capacity(self.bytes);
        data.extend_from_slice(input);
        mask_high(&mut data, self.input_bits);
        let layout = self.alloc.layout();
        let mut args = Vec::new();
        let mut w = layout.empty();
        for step in &self.steps {
            match *step {
                Step::Witness { slot, value, .. } => {
                    let range = value.offset..value.offset + value.bytes();
                    layout.write(slot, &mut w.w, &data[range.clone()], value.bits);
                    data.extend_from_within(range);
                }
                Step::Constant { ref bytes, .. } => data.extend_from_slice(bytes),
                Step::Call { ref call, .. } => call.run(&mut data, &mut args),
                Step::Split { source, .. } => {
                    if source.bits <= 8 {
                        data.extend(decomposition::split_byte(data[source.offset], source.bits));
                    }
                }
                Step::Join { halves, bits, .. } => {
                    if bits <= 8 {
                        let [lo, hi] = halves;
                        data.push(decomposition::join_byte(data[lo], data[hi], bits));
                    } else {
                        for i in halves {
                            data.extend_from_within(i..i + bits / 16);
                        }
                    }
                }
                Step::AndAdvice {
                    operands: [a, b],
                    bytes,
                    ..
                } => {
                    for i in 0..bytes {
                        data.push(data[a + i] & data[b + i]);
                    }
                }
                Step::And {
                    slot,
                    offsets: [a, b, c],
                    bits,
                } => {
                    layout.write(slot, &mut w.a_prime, &data[a..], bits);
                    layout.write(slot, &mut w.b_prime, &data[b..], bits);
                    layout.write(slot, &mut w.c_prime, &data[c..], bits);
                }
                Step::F128Mult { slot, offsets } => {
                    for (channel, offset) in [&mut w.a, &mut w.b, &mut w.c].into_iter().zip(offsets)
                    {
                        layout.write(slot, channel, &data[offset..], EXTENSION_BITS);
                    }
                }
                Step::Port {
                    slot,
                    direction,
                    target,
                } => {
                    let channel = match direction {
                        Direction::Send => &mut w.l,
                        Direction::Receive => &mut w.r,
                    };
                    layout.write(slot, channel, &data[target.offset..], target.bits);
                }
            }
        }
        Ok(w)
    }
}
