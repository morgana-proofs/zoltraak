//! Each operation keeps its own matrix. A split followed by small transforms
//! and a join stays decomposed, even for values wider than a machine word.

use super::{Builder, Direction, Layout, Operation, Shape, Step, Witness};
use crate::{EXTENSION_BITS, Error, Result};
use bitvec::{order::Lsb0, view::BitView};
use std::{ops::Range, sync::Arc};

/// Offsets are byte addresses in the register file. A slot identifies the
/// corresponding physical allocation in [Layout], measured in bits.
#[derive(Debug)]
pub enum Instruction {
    NewWitness {
        slot: usize,
        offset: usize,
        /// Logical register width used by affine operations and constraints.
        bits: usize,
    },
    SplitWitness {
        offset: usize,
        output: usize,
        bits: usize,
    },
    JoinTerminal {
        halves: [usize; 2],
        offset: usize,
        bits: usize,
    },
    Affine(AffineMap),
    AssertF128Mult {
        slot: usize,
        offsets: [usize; 3],
    },
    AssertAnd {
        slot: usize,
        offsets: [usize; 3],
        bits: usize,
    },
    Port {
        slot: usize,
        direction: Direction,
        offset: usize,
        bits: usize,
    },
}

/// Input and output ranges address logical bits in the byte-aligned register file.
/// Columns follow the input buffers in order, low bit first in each byte.
/// Each column is the concatenation of its contributions to all outputs.
#[derive(Debug)]
pub struct AffineMap {
    pub inputs: Vec<Range<usize>>,
    pub outputs: Vec<Range<usize>>,
    pub constant: Vec<u8>,
    pub columns: Vec<Vec<u8>>,
}

impl AffineMap {
    pub(super) fn describe<I: Shape, O: Shape>(
        inputs: &[Range<usize>],
        outputs: &[Range<usize>],
        op: &Operation<I, O>,
    ) -> Self {
        let mut x = vec![0; inputs.iter().map(|r| r.len().div_ceil(8)).sum()];
        let apply = |mut bytes: &[u8]| {
            let mut output = Vec::new();
            O::write((op.evaluate)(I::read(&mut bytes)), &mut output);
            output
        };
        let constant = apply(&x);
        let mut columns = Vec::with_capacity(inputs.iter().map(Range::len).sum());
        let mut base = 0;
        for input in inputs {
            for j in 0..input.len() {
                x[base + j / 8] = 1 << (j % 8);
                let mut column = apply(&x);
                x[base + j / 8] = 0;
                // f(e_j) XOR f(0) is the j-th linear column.
                for (byte, c) in column.iter_mut().zip(&constant) {
                    *byte ^= c;
                }
                columns.push(column);
            }
            base += input.len().div_ceil(8);
        }
        Self {
            inputs: inputs.to_vec(),
            outputs: outputs.to_vec(),
            constant,
            columns,
        }
    }

    fn apply(&self, data: &mut [u8]) {
        let Some(first) = self.outputs.first() else {
            return;
        };
        let (inputs, rest) = data.split_at_mut(first.start / 8);
        let output = &mut rest[..self.constant.len()];
        output.copy_from_slice(&self.constant);
        let inputs = inputs.view_bits::<Lsb0>();
        let bits = self
            .inputs
            .iter()
            .flat_map(|r| inputs[r.clone()].iter().by_vals());
        for (set, column) in bits.zip(&self.columns) {
            if set {
                for (y, c) in output.iter_mut().zip(column) {
                    *y ^= c;
                }
            }
        }
    }
}

/// The fixed relation, independent of the private input and advice.
#[derive(Debug)]
pub struct Description {
    instructions: Vec<Instruction>,
    pub layout: Arc<Layout>,
    bytes: usize,
}

impl Description {
    pub fn instructions(&self) -> &[Instruction] {
        &self.instructions
    }

    /// Reconstruct every target from w alone, then check all supplied channels
    /// and products. Send/receive matching belongs to the enclosing program.
    pub fn check(&self, witness: &Witness) -> Result<()> {
        let mut data = vec![0; self.bytes];
        let w = witness.w.view_bits::<Lsb0>();
        let field = [&witness.a, &witness.b, &witness.c];
        let and = [&witness.a_prime, &witness.b_prime, &witness.c_prime];
        let buffers = [&witness.w]
            .into_iter()
            .chain(field)
            .chain(and)
            .chain([&witness.l, &witness.r]);
        for (buf, bits) in buffers.zip(self.layout.bits) {
            if buf.len() != bits.div_ceil(8) || buf.view_bits::<Lsb0>()[bits..].any() {
                return Err(Error::Statement("wrong buffer length or trailing bits"));
            }
        }
        let check = |slot, channel: &[u8], value: &[u8], bits| -> Result<()> {
            let target = channel.view_bits::<Lsb0>();
            for part in self.layout.parts(slot) {
                let n = part.bits.min(bits - part.first);
                let (actual, padding) = target[part.offset..part.offset + part.bits].split_at(n);
                if actual != value.view_bits::<Lsb0>()[part.first..part.first + n] || padding.any()
                {
                    return Err(Error::Statement("incorrect target"));
                }
            }
            Ok(())
        };
        for instruction in self.instructions() {
            match *instruction {
                Instruction::NewWitness { slot, offset, bits } => {
                    for (dst, src) in self.layout.moves(slot, bits) {
                        data[offset..].view_bits_mut::<Lsb0>()[dst].copy_from_bitslice(&w[src]);
                    }
                }
                Instruction::Affine(ref op) => op.apply(&mut data),
                Instruction::SplitWitness {
                    offset,
                    output,
                    bits,
                } => {
                    if bits <= 8 {
                        let halves = super::decomposition::split_byte(data[offset], bits);
                        data[output..output + 2].copy_from_slice(&halves);
                    }
                }
                Instruction::JoinTerminal {
                    halves,
                    offset,
                    bits,
                } => {
                    if bits <= 8 {
                        let [lo, hi] = halves;
                        data[offset] = super::decomposition::join_byte(data[lo], data[hi], bits);
                    } else {
                        let h = bits / 16;
                        for (i, src) in halves.into_iter().enumerate() {
                            data.copy_within(src..src + h, offset + i * h);
                        }
                    }
                }
                Instruction::AssertF128Mult { slot, offsets } => {
                    let operands = offsets.map(|i| &data[i..i + EXTENSION_BITS / 8]);
                    for (channel, value) in field.into_iter().zip(operands) {
                        check(slot, channel, value, EXTENSION_BITS)?;
                    }
                    let [a, b, c] = operands.map(crate::extension_from_bytes);
                    if a * b != c {
                        return Err(Error::Statement("unsatisfied F128 multiplication"));
                    }
                }
                Instruction::AssertAnd {
                    slot,
                    offsets,
                    bits,
                } => {
                    let bytes = bits.div_ceil(8);
                    let operands = offsets.map(|i| &data[i..i + bytes]);
                    for (channel, value) in and.into_iter().zip(operands) {
                        check(slot, channel, value, bits)?;
                    }
                    let [a, b, c] = operands;
                    if (0..bytes).any(|i| a[i] & b[i] != c[i]) {
                        return Err(Error::Statement("unsatisfied AND constraint"));
                    }
                }
                Instruction::Port {
                    slot,
                    direction,
                    offset,
                    bits,
                } => {
                    let channel = match direction {
                        Direction::Send => &witness.l,
                        Direction::Receive => &witness.r,
                    };
                    check(slot, channel, &data[offset..], bits)?;
                }
            }
        }
        Ok(())
    }
}

impl Builder {
    pub fn description(&self) -> Description {
        let mut instructions = Vec::new();
        for step in &self.steps {
            instructions.push(match *step {
                Step::Witness {
                    slot,
                    value,
                    offset,
                } => Instruction::NewWitness {
                    slot,
                    offset,
                    bits: value.bits,
                },
                Step::Constant { wire, ref bytes } => Instruction::Affine(AffineMap {
                    inputs: vec![],
                    outputs: std::iter::once(wire.range()).collect(),
                    constant: bytes.clone(),
                    columns: vec![],
                }),
                Step::Call { affine: false, .. } | Step::AndAdvice { .. } => continue,
                Step::Call { ref call, .. } => Instruction::Affine(call.describe()),
                Step::Split { source, output } => Instruction::SplitWitness {
                    offset: source.offset,
                    output,
                    bits: source.bits,
                },
                Step::Join {
                    halves,
                    offset,
                    bits,
                } => Instruction::JoinTerminal {
                    halves,
                    offset,
                    bits,
                },
                Step::F128Mult { slot, offsets } => Instruction::AssertF128Mult { slot, offsets },
                Step::Port {
                    slot,
                    direction,
                    target,
                } => Instruction::Port {
                    slot,
                    direction,
                    offset: target.offset,
                    bits: target.bits,
                },
                Step::And {
                    slot,
                    offsets,
                    bits,
                } => Instruction::AssertAnd {
                    slot,
                    offsets,
                    bits,
                },
            });
        }
        Description {
            instructions,
            layout: self.alloc.layout().clone(),
            bytes: self.bytes,
        }
    }
}
