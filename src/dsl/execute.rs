//! A witness frame keeps its registers across calls and advice requests.
use super::{Bit, Kernel, Source, Word};
#[cfg(not(feature = "prover"))]
use crate::{E as F128, K as F64};
use crate::{Error, Result};
#[cfg(feature = "prover")]
use primitives::field::{F64, F128};
use std::ops::Range;

#[derive(Clone, Copy)]
pub(super) enum WordOp {
    Xor(Word, Word),
    And(Word, Word),
    Mask(Bit, Word),
    Decode(Word, u64),
    RotateLeft(Word, u32),
    Slice(Word, u8, u64),
    Add32(Word, Word),
    Add(Word, Word),
    Mul64(Word, Word),
}

pub(super) enum Instruction {
    Field(super::affine::Apply),
    Word(usize, WordOp),
    BitAnd(Bit, Bit, Bit),
    Pack(usize, Vec<Bit>),
    Lookup(usize, Word, Vec<u64>),
    Mul128(usize, [Word; 2], [Word; 2]),
    Call(Word, Vec<Word>, Range<usize>),
    Advice(&'static str, Vec<Word>, Range<usize>),
    StaticAdvice(&'static str, &'static str, Vec<Word>, Range<usize>),
}

/// These are witness requests. The call tuple is also in the compiled relation.
pub enum Request {
    Call {
        target: u32,
        arguments: Vec<u64>,
    },
    Advice {
        site: &'static str,
        context: Vec<u64>,
    },
}

pub struct Finished {
    pub outputs: Vec<u64>,
    /// Physical component IDs and their packed witness words, ready for `pack_frames`.
    pub frames: [(u32, Vec<u64>); 1],
}

pub enum Stage<'a> {
    Waiting(Request, Continuation<'a>),
    Finished(Finished),
}

struct Frame<'a> {
    definition: &'a Kernel,
    pc: usize,
    registers: Vec<u64>,
}

/// Owns the partially filled frame. Resuming consumes this handle.
pub struct Continuation<'a> {
    frame: Frame<'a>,
    destination: Range<usize>,
}

impl<'a> Continuation<'a> {
    pub fn expected_words(&self) -> usize {
        self.destination.len()
    }

    pub fn resume(mut self, response: &[u64]) -> Result<Stage<'a>> {
        if response.len() != self.destination.len() {
            return Err(Error::must_not_happen(crate::ErrorPath::Witness, "DSL witness response length"));
        }
        self.frame.registers[self.destination].copy_from_slice(response);
        self.frame.run()
    }
}

impl Kernel {
    /// The Boolean and field matrices already contain affine substitutions. Execute a
    /// recipe only if a physical frame, return value or later witness request reads it.
    pub(super) fn prune(&mut self) {
        fn mark(live: &mut [bool], w: Word) {
            if let Source::Register(i) = w.0 {
                live[i as usize] = true;
            }
        }
        let mut live = vec![false; self.registers];
        for &i in &self.columns {
            live[i] = true;
        }
        for &w in &self.outputs {
            mark(&mut live, w);
        }
        self.code.reverse();
        self.code.retain(|op| {
            match op {
                Instruction::Field(f) if !live[f.out.clone()].iter().any(|v| *v) => return false,
                Instruction::Word(i, _) | Instruction::Pack(i, _) | Instruction::Lookup(i, ..)
                    if !live[*i] =>
                {
                    return false;
                }
                Instruction::BitAnd(out, ..) if !live[out.word.register()] => return false,
                Instruction::Mul128(i, ..) if !live[*i] && !live[*i + 1] => return false,
                _ => {}
            }
            let mut read = |w| mark(&mut live, w);
            match op {
                Instruction::Field(f) => {
                    for &(i, _) in &f.a.terms {
                        read(Word::slot(i as usize));
                    }
                    if let super::affine::Op::Product(b) = &f.op {
                        for &(i, _) in &b.terms {
                            read(Word::slot(i as usize));
                        }
                    }
                }
                Instruction::Word(_, op) => match *op {
                    WordOp::Xor(a, b)
                    | WordOp::And(a, b)
                    | WordOp::Add(a, b)
                    | WordOp::Add32(a, b)
                    | WordOp::Mul64(a, b) => {
                        read(a);
                        read(b);
                    }
                    WordOp::Mask(bit, w) => {
                        read(bit.word);
                        read(w);
                    }
                    WordOp::Decode(w, _) | WordOp::RotateLeft(w, _) | WordOp::Slice(w, ..) => {
                        read(w)
                    }
                },
                Instruction::BitAnd(_, a, b) => {
                    read(a.word);
                    read(b.word);
                }
                Instruction::Pack(_, bits) => bits.iter().for_each(|b| read(b.word)),
                Instruction::Lookup(_, index, _) => read(*index),
                Instruction::Mul128(_, a, b) => a.iter().chain(b).copied().for_each(read),
                Instruction::Call(target, args, _) => {
                    read(*target);
                    args.iter().copied().for_each(read);
                }
                Instruction::Advice(_, ctx, _) | Instruction::StaticAdvice(_, _, ctx, _) => {
                    ctx.iter().copied().for_each(read);
                }
            }
            true
        });
        self.code.reverse();
    }

    pub fn start(&self, arguments: &[u64]) -> Result<Stage<'_>> {
        if arguments.len() != self.inputs {
            return Err(Error::must_not_happen(crate::ErrorPath::Witness, "DSL component argument length"));
        }
        let mut registers = vec![0; self.registers];
        registers[..arguments.len()].copy_from_slice(arguments);
        Frame {
            definition: self,
            pc: 0,
            registers,
        }
        .run()
    }
}

impl<'a> Frame<'a> {
    fn run(mut self) -> Result<Stage<'a>> {
        while let Some(op) = self.definition.code.get(self.pc) {
            self.pc += 1;
            let read = |w: Word| w.read(&self.registers);
            let words = |ws: &[Word]| ws.iter().map(|w| read(*w)).collect();
            match op {
                Instruction::Field(f) => {
                    let eval = |a: &crate::description::FieldAffine| {
                        let [mut lo, mut hi] = a.constant;
                        for &(i, [x, y]) in &a.terms {
                            let v = self.registers[i as usize];
                            let scale = |c| match c {
                                0 => 0,
                                1 => v,
                                _ => (F64(v) * F64(c)).0,
                            };
                            lo ^= scale(x);
                            hi ^= scale(y);
                        }
                        F128::new(lo, hi)
                    };
                    let a = eval(&f.a);
                    let value = match &f.op {
                        super::affine::Op::Copy => a,
                        super::affine::Op::Product(b) => {
                            let b = eval(b);
                            if f.out.len() == 1 {
                                F128::new((F64(a.c0) * F64(b.c0)).0, 0)
                            } else {
                                a * b
                            }
                        }
                        super::affine::Op::Inverse => {
                            if a == F128::new(0, 0) {
                                return Err(Error::must_not_happen(crate::ErrorPath::Witness, "DSL nonzero"));
                            }
                            a.inv()
                        }
                    };
                    self.registers[f.out.clone()]
                        .copy_from_slice(&[value.c0, value.c1][..f.out.len()]);
                }
                &Instruction::Word(out, op) => {
                    self.registers[out] = match op {
                        WordOp::Xor(a, b) => read(a) ^ read(b),
                        WordOp::And(a, b) => read(a) & read(b),
                        WordOp::Mask(bit, w) => {
                            0u64.wrapping_sub(bit.read(&self.registers)) & read(w)
                        }
                        WordOp::Decode(index, mask) => 1u64 << (read(index) & mask),
                        WordOp::RotateLeft(a, n) => read(a).rotate_left(n),
                        WordOp::Slice(a, offset, mask) => (read(a) >> offset) & mask,
                        WordOp::Add(a, b) => read(a).wrapping_add(read(b)),
                        WordOp::Add32(a, b) => {
                            u64::from((read(a) as u32).wrapping_add(read(b) as u32))
                        }
                        WordOp::Mul64(a, b) => (F64(read(a)) * F64(read(b))).0,
                    };
                }
                &Instruction::BitAnd(out, a, b) => {
                    let value = a.read(&self.registers) & b.read(&self.registers);
                    let i = out.word.register();
                    let mask = 1u64 << out.index;
                    self.registers[i] = (self.registers[i] & !mask) | (value << out.index);
                }
                Instruction::Pack(out, bits) => {
                    self.registers[*out] = bits
                        .iter()
                        .enumerate()
                        .fold(0, |v, (i, b)| v | (b.read(&self.registers) << i));
                }
                Instruction::Lookup(out, index, table) => {
                    self.registers[*out] = table[read(*index) as usize & (table.len() - 1)];
                }
                &Instruction::Mul128(out, a, b) => {
                    let field = |[lo, hi]: [Word; 2]| F128::new(read(lo), read(hi));
                    let v = field(a) * field(b);
                    self.registers[out..out + 2].copy_from_slice(&[v.c0, v.c1]);
                }
                Instruction::Call(target, args, dest) => {
                    let target = u32::try_from(read(*target))
                        .map_err(|_| Error::must_not_happen(crate::ErrorPath::Witness, "DSL component ID exceeds u32"))?;
                    let request = Request::Call {
                        target,
                        arguments: words(args),
                    };
                    return Ok(Stage::Waiting(
                        request,
                        Continuation {
                            frame: self,
                            destination: dest.clone(),
                        },
                    ));
                }
                Instruction::Advice(site, context, dest) => {
                    let request = Request::Advice {
                        site,
                        context: words(context),
                    };
                    return Ok(Stage::Waiting(
                        request,
                        Continuation {
                            frame: self,
                            destination: dest.clone(),
                        },
                    ));
                }
                Instruction::StaticAdvice(..) => {
                    return Err(Error::must_not_happen(crate::ErrorPath::Witness, "static advice requires compiled witness code"));
                }
            }
        }
        let outputs = self
            .definition
            .outputs
            .iter()
            .map(|w| w.read(&self.registers))
            .collect();
        let words = if self.definition.identity_projection {
            self.registers
        } else if self.definition.columns.is_empty() {
            vec![0]
        } else {
            self.definition
                .columns
                .iter()
                .map(|&i| self.registers[i])
                .collect()
        };
        let frames = [(self.definition.id, words)];
        Ok(Stage::Finished(Finished { outputs, frames }))
    }
}
