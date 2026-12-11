//! Reusable local circuits with aligned, power-of-two matrix blocks.
use super::{Binding, Builder, Definition, Instruction, Source, Word, WordOp, affine};
use crate::description::{AffineBit, FieldAffine, Layer, WordSource};
use std::ops::Range;

#[derive(Clone)]
pub(super) struct Block {
    pub words: Range<usize>,
    pub bit_view: bool,
    pub bit_rows: Option<Range<usize>>,
    pub field_rows: Option<Range<usize>>,
}

/// An inline circuit whose inputs, private registers and constraint rows occupy
/// fixed local positions. Instances allocate padded blocks in their parent frame.
/// Subcircuits contain local operations and have no ports, calls or nested instances.
#[derive(Clone)]
pub struct Subcircuit {
    body: Builder,
    outputs: Vec<Word>,
    words: usize,
    bit_view: bool,
}

impl Subcircuit {
    pub fn new(definition: Definition) -> Self {
        let Definition { body, outputs, .. } = definition;
        assert!(body.subcircuit_blocks.is_empty(), "nested subcircuits");
        assert!(
            body.checks.left.is_empty() && body.checks.right.is_empty(),
            "subcircuit ports"
        );
        assert!(
            body.code.iter().all(|op| !matches!(
                op,
                Instruction::Call(..) | Instruction::Advice(..) | Instruction::StaticAdvice(..)
            )),
            "subcircuit requires local operations"
        );
        let words = body.checks.bindings.len().max(1).next_power_of_two();
        let bit_view = !body.checks.boolean.left.is_empty()
            || body.checks.bindings.iter().any(|binding| binding.bind_bits);
        Self {
            body,
            outputs,
            words,
            bit_view,
        }
    }

    pub fn input_words(&self) -> usize {
        self.body.inputs
    }
    pub fn output_words(&self) -> usize {
        self.outputs.len()
    }
    pub fn witness_words(&self) -> usize {
        self.words
    }

    pub fn word_and() -> Self {
        let mut b = Builder::new(2);
        let out = b.and(b.input(0), b.input(1));
        Self::new(b.finish(&[out]))
    }

    pub fn add32() -> Self {
        let mut b = Builder::new(2);
        let out = b.add32(b.input(0), b.input(1));
        Self::new(b.finish(&[out]))
    }

    pub fn mul64() -> Self {
        let mut b = Builder::new(2);
        let out = b.mul64(b.input(0), b.input(1));
        Self::new(b.finish(&[out]))
    }
}

fn word(w: Word, offset: usize) -> Word {
    match w.0 {
        Source::Register(i) => Word::slot(i as usize + offset),
        Source::Constant(_) => w,
    }
}

fn bit(b: super::Bit, offset: usize) -> super::Bit {
    word(b.word, offset).bit(b.index)
}

fn bit_form(mut f: AffineBit, offset: usize) -> AffineBit {
    for i in &mut f.terms {
        *i += (64 * offset) as u32;
    }
    f
}

fn field_form(mut f: FieldAffine, offset: usize) -> FieldAffine {
    for (i, _) in &mut f.terms {
        *i += offset as u32;
    }
    f
}

fn source(s: WordSource, offset: usize) -> WordSource {
    match s {
        WordSource::Witness(i) => WordSource::Witness(i + offset as u32),
        WordSource::Affine(rows) => {
            WordSource::Affine(rows.into_iter().map(|r| bit_form(r, offset)).collect())
        }
        WordSource::Constant(_) => s,
    }
}

fn instruction(op: Instruction, offset: usize) -> Instruction {
    match op {
        Instruction::Field(f) => Instruction::Field(affine::Apply {
            out: f.out.start + offset..f.out.end + offset,
            a: field_form(f.a, offset),
            op: match f.op {
                affine::Op::Product(b) => affine::Op::Product(field_form(b, offset)),
                other => other,
            },
        }),
        Instruction::Word(out, op) => {
            let op = match op {
                WordOp::Xor(a, b) => WordOp::Xor(word(a, offset), word(b, offset)),
                WordOp::And(a, b) => WordOp::And(word(a, offset), word(b, offset)),
                WordOp::Add(a, b) => WordOp::Add(word(a, offset), word(b, offset)),
                WordOp::Add32(a, b) => WordOp::Add32(word(a, offset), word(b, offset)),
                WordOp::Mul64(a, b) => WordOp::Mul64(word(a, offset), word(b, offset)),
                WordOp::Mask(a, b) => WordOp::Mask(bit(a, offset), word(b, offset)),
                WordOp::Decode(a, n) => WordOp::Decode(word(a, offset), n),
                WordOp::RotateLeft(a, n) => WordOp::RotateLeft(word(a, offset), n),
                WordOp::Slice(a, n, m) => WordOp::Slice(word(a, offset), n, m),
            };
            Instruction::Word(out + offset, op)
        }
        Instruction::BitAnd(o, a, b) => {
            Instruction::BitAnd(bit(o, offset), bit(a, offset), bit(b, offset))
        }
        Instruction::Pack(o, bs) => {
            Instruction::Pack(o + offset, bs.into_iter().map(|b| bit(b, offset)).collect())
        }
        Instruction::Lookup(o, w, t) => Instruction::Lookup(o + offset, word(w, offset), t),
        Instruction::Mul128(o, a, b) => Instruction::Mul128(
            o + offset,
            a.map(|w| word(w, offset)),
            b.map(|w| word(w, offset)),
        ),
        _ => unreachable!("subcircuit requires local operations"),
    }
}

fn pad_rows(layer: &mut Layer, length: usize) {
    layer.left.resize(length, AffineBit::default());
    layer.right.resize(length, AffineBit::default());
    layer.add.resize(length, AffineBit::default());
}

impl Builder {
    /// Inline one instance. Its register block and each matrix's row block are
    /// aligned to their own power-of-two size. The returned words can be used by
    /// subsequent operations, including another instance of the same subcircuit.
    pub fn subcircuit(&mut self, circuit: &Subcircuit, args: &[Word]) -> Vec<Word> {
        assert_eq!(args.len(), circuit.input_words(), "subcircuit input arity");
        self.bit_cursor = None;
        let start = self.checks.bindings.len().next_multiple_of(circuit.words);
        self.reserve(start - self.checks.bindings.len());
        self.reserve(circuit.words);
        for (i, local) in circuit.body.checks.bindings.iter().cloned().enumerate() {
            self.checks.bindings[start + i] = Binding {
                bits: source(local.bits, start),
                native: super::field::Expr(field_form(local.native.0, start)),
                ..local
            };
        }
        // Bind the local input block to the caller's existing affine views.
        for (i, &arg) in args.iter().enumerate() {
            let local = Word::slot(start + i);
            self.code.push(Instruction::Word(
                start + i,
                WordOp::Xor(arg, Word::constant(0)),
            ));
            if circuit.bit_view {
                for lane in 0..64 {
                    self.assert_bit_eq(local.bit(lane), arg.bit(lane));
                }
            } else {
                let equality = self
                    .checks
                    .native_word(local)
                    .add(&self.checks.native_word(arg));
                self.field_zero(equality);
            }
        }
        let local = &circuit.body.checks;
        let bit_rows = if local.boolean.left.is_empty() {
            None
        } else {
            let bit_rows = local.boolean.left.len().next_power_of_two();
            let first = self.checks.boolean.left.len().next_multiple_of(bit_rows);
            pad_rows(&mut self.checks.boolean, first);
            self.checks.boolean.left.extend(
                local
                    .boolean
                    .left
                    .iter()
                    .cloned()
                    .map(|r| bit_form(r, start)),
            );
            self.checks.boolean.right.extend(
                local
                    .boolean
                    .right
                    .iter()
                    .cloned()
                    .map(|r| bit_form(r, start)),
            );
            self.checks.boolean.add.extend(
                local
                    .boolean
                    .add
                    .iter()
                    .cloned()
                    .map(|r| bit_form(r, start)),
            );
            pad_rows(&mut self.checks.boolean, first + bit_rows);
            Some(first..first + bit_rows)
        };
        let field_rows = if !local.fields.is_empty() {
            let rows = local.fields.len().next_power_of_two();
            let first = self.checks.fields.len().next_multiple_of(rows);
            self.checks.fields.resize(first, Default::default());
            self.checks.fields.extend(
                local
                    .fields
                    .iter()
                    .cloned()
                    .map(|row| row.map(|r| field_form(r, start))),
            );
            self.checks.fields.resize(first + rows, Default::default());
            Some(first..first + rows)
        } else {
            None
        };
        self.subcircuit_blocks.push(Block {
            words: start..start + circuit.words,
            bit_view: circuit.bit_view,
            bit_rows,
            field_rows,
        });
        self.code.extend(
            circuit
                .body
                .code
                .iter()
                .cloned()
                .map(|op| instruction(op, start)),
        );
        circuit.outputs.iter().map(|&w| word(w, start)).collect()
    }
}
