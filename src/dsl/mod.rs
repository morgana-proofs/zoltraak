//! A Rust DSL for RCS components. A definition emits constraints and a staged
//! machine-word witness program. Calls and advice can occur between any two operations.
//! A mixed component commits one frame per visit. Words used by bit operations
//! supply packed Boolean columns. Field rows can read those columns and the
//! native-only words in the same frame.
//!
//! ```
//! use rcs::dsl::{Builder, Program};
//! let mut b = Builder::new(2);
//! let (a, x) = (b.input(0), b.input(1));
//! let product = b.mul64(a, x);
//! let flag = b.and_bits(product.bit(17), x.bit(9));
//! let packed_flag = b.pack_bits(&[flag]);
//! let result = b.mul64(product, packed_flag);
//! let program = Program::compile(0, vec![b.finish(&[result])])?;
//! let run = program.run(0, &[5, 512], |_, _, _, _| unreachable!())?;
//! # assert_eq!(run.frames.len(), 1);
//! # Ok::<(), rcs::Error>(())
//! ```
//!
//! A call receipt binds its arguments followed by its results. At the entry
//! component these words form the statement's public input. A permutation-only
//! definition supplies its own ports. Its returned words are available to the coordinator.
pub(crate) mod affine;
mod execute;
pub(crate) mod field;
mod lower;
mod program;
mod native;
mod registry;
mod rust;
pub mod typed;
pub(crate) use rust::rust_recursive_witness;
mod witness_graph;
mod subcircuit;
pub use subcircuit::Subcircuit;

use field::Expr;
use crate::description::{AffineBit, FieldRow, Layer, WordSource};
use crate::{E, K};
pub use execute::{Continuation, Finished, Request, Stage};
use execute::{Instruction, WordOp};
pub use lower::CompiledComponent;
pub use program::{Execution, External, Program};
pub use witness_graph::{
    InputId, InputKind, WitnessComputeGroup, WitnessGraph, WitnessGroup, WitnessImage, WitnessInput,
    WitnessOutput, WitnessStep,
};
pub use zoltraak_witness_runtime::NativeHost;
pub use zoltraak_witness_runtime::scheduler;
use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
    Constant(u64),
    Register(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Word(Source);

impl Word {
    pub const fn constant(value: u64) -> Self {
        Self(Source::Constant(value))
    }
    pub fn bit(self, index: u8) -> Bit {
        assert!(index < 64);
        Bit { word: self, index }
    }
    pub(crate) fn slot(i: usize) -> Self {
        Self(Source::Register(
            u32::try_from(i).expect("DSL register index"),
        ))
    }
    fn register(self) -> usize {
        let Source::Register(i) = self.0 else {
            unreachable!("register destination")
        };
        i as usize
    }
    fn read(self, words: &[u64]) -> u64 {
        match self.0 {
            Source::Register(i) => words[i as usize],
            Source::Constant(v) => v,
        }
    }
    pub(crate) fn raw(self) -> WordSource {
        match self.0 {
            Source::Register(i) => WordSource::Witness(i),
            Source::Constant(v) => WordSource::Constant(v),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bit {
    word: Word,
    index: u8,
}
/// A checked one-hot decoding shared by several fixed tables.
#[derive(Clone, Copy)]
pub struct Selector {
    index: Word,
    flags: Word,
    len: usize,
}
impl Bit {
    fn read(self, words: &[u64]) -> u64 {
        (self.word.read(words) >> self.index) & 1
    }
}

/// The same logical word may be an affine expression in either proof view.
#[derive(Clone)]
struct Binding {
    bits: WordSource,
    native: Expr,
    unsigned_bits: u8,
    /// A native consumer of an arbitrary bit permutation needs its packed result.
    bind_bits: bool,
}

#[derive(Clone, Default)]
struct Checks {
    bindings: Vec<Binding>,
    boolean: Layer,
    fields: Vec<FieldRow>,
    left: Vec<Vec<Word>>,
    right: Vec<Vec<Word>>,
}
impl Checks {
    fn linear_bit(&self, b: Bit) -> AffineBit {
        match b.word.0 {
            Source::Constant(v) => AffineBit::constant(v >> b.index & 1 != 0),
            Source::Register(i) => {
                let binding = &self.bindings[i as usize];
                if b.index < binding.unsigned_bits {
                    binding.bits.bit(b.index.into())
                } else {
                    AffineBit::default()
                }
            }
        }
    }
    fn native_word(&self, word: Word) -> Expr {
        match word.0 {
            Source::Constant(_) => Expr::word(&word.raw()),
            Source::Register(i) => self.bindings[i as usize].native.clone(),
        }
    }
    fn native_pair(&self, [lo, hi]: [Word; 2]) -> Expr {
        self.native_word(lo)
            .add(&self.native_word(hi).scale(E::new(0, 1)))
    }
    fn bit_row(&mut self, a: AffineBit, b: AffineBit, c: AffineBit) {
        self.boolean.left.push(a);
        self.boolean.right.push(b);
        self.boolean.add.push(c);
    }
    fn zero_bit(&mut self, v: AffineBit) {
        if v.constant || !v.terms.is_empty() {
            self.bit_row(AffineBit::default(), AffineBit::default(), v);
        }
    }
}

#[derive(Clone)]
pub struct Builder {
    origin: &'static std::panic::Location<'static>,
    inputs: usize,
    code: Vec<Instruction>,
    checks: Checks,
    bit_cursor: Option<(Word, u8)>,
    subcircuit_blocks: Vec<subcircuit::Block>,
}

pub struct Definition {
    body: Builder,
    outputs: Vec<Word>,
    callable: bool,
}

impl Definition {
    /// Keep a word-addressed frame for a component that only forwards field
    /// words through its ports. The native R1CS format includes a zero row.
    pub fn word_frame(mut self) -> Self {
        if self.body.checks.fields.is_empty() {
            self.body.checks.fields.push(Default::default());
        }
        self
    }
}

pub struct Kernel {
    origin: &'static std::panic::Location<'static>,
    inputs: usize,
    registers: usize,
    code: Vec<Instruction>,
    outputs: Vec<Word>,
    callable: bool,
    id: u32,
    columns: Vec<usize>,
    identity_projection: bool,
}

impl Builder {
    pub(crate) fn width(&self, word: Word) -> u8 {
        match word.0 {
            Source::Constant(v) => (64 - v.leading_zeros()) as u8,
            Source::Register(i) => self.checks.bindings[i as usize].unsigned_bits,
        }
    }
    pub(crate) fn ports(&mut self, left: Vec<Vec<Word>>, right: Vec<Vec<Word>>) {
        self.checks.left = left;
        self.checks.right = right;
    }
    #[track_caller]
    pub fn new(input_words: usize) -> Self {
        let mut b = Self {
            origin: std::panic::Location::caller(),
            inputs: input_words,
            code: Vec::new(),
            checks: Checks::default(),
            bit_cursor: None,
            subcircuit_blocks: Vec::new(),
        };
        b.reserve(input_words);
        b
    }
    pub fn input(&self, index: usize) -> Word {
        assert!(index < self.inputs);
        Word::slot(index)
    }
    fn reserve(&mut self, count: usize) -> Range<usize> {
        let start = self.checks.bindings.len();
        let range = start..start + count;
        assert!(
            range.end <= u32::MAX as usize / 64 + 1,
            "DSL bit index exceeds u32"
        );
        for i in range.clone() {
            let raw = Word::slot(i).raw();
            self.checks.bindings.push(Binding {
                native: Expr::word(&raw),
                bits: raw,
                unsigned_bits: 64,
                bind_bits: false,
            });
        }
        range
    }
    fn word_op(&mut self, op: WordOp) -> Word {
        let i = self.reserve(1).start;
        self.code.push(Instruction::Word(i, op));
        Word::slot(i)
    }
    fn bit_view(&mut self, w: Word, mut bits: Vec<AffineBit>) {
        let b = &mut self.checks.bindings[w.register()];
        let width = bits
            .iter()
            .rposition(|bit| bit.constant || !bit.terms.is_empty())
            .map_or(0, |i| i + 1);
        bits.truncate(width);
        b.unsigned_bits = bits.len() as u8;
        b.bits = WordSource::Affine(bits);
        b.bind_bits = true;
    }
    /// Word XOR is affine in both views.
    pub fn xor(&mut self, a: Word, b: Word) -> Word {
        if a == b {
            return Word::constant(0);
        }
        match (a.0, b.0) {
            (Source::Constant(0), _) => return b,
            (_, Source::Constant(0)) => return a,
            (Source::Constant(x), Source::Constant(y)) => return Word::constant(x ^ y),
            _ => {}
        }
        let out = self.word_op(WordOp::Xor(a, b));
        let bits = (0..64)
            .map(|i| {
                self.checks
                    .linear_bit(a.bit(i))
                    .xor(self.checks.linear_bit(b.bit(i)))
            })
            .collect();
        let native = self.checks.native_word(a).add(&self.checks.native_word(b));
        self.bit_view(out, bits);
        let binding = &mut self.checks.bindings[out.register()];
        binding.native = native;
        binding.bind_bits = false;
        out
    }
    pub fn rotate_left(&mut self, a: Word, amount: u32) -> Word {
        let n = amount % 64;
        if n == 0 {
            return a;
        }
        if let Source::Constant(x) = a.0 {
            return Word::constant(x.rotate_left(n));
        }
        let bits = (0..64)
            .map(|i| self.checks.linear_bit(a.bit(((i + 64 - n) % 64) as u8)))
            .collect();
        let out = self.word_op(WordOp::RotateLeft(a, n));
        self.bit_view(out, bits);
        out
    }
    pub fn slice(&mut self, word: Word, first: u8, width: u8) -> Word {
        assert!(u16::from(first) + u16::from(width) <= 64);
        if width == 0 {
            return Word::constant(0);
        }
        if width == 64 {
            return word;
        }
        let mask = (1u64 << width) - 1;
        if let Source::Constant(v) = word.0 {
            return Word::constant((v >> first) & mask);
        }
        let bits = (first..first + width)
            .map(|i| self.checks.linear_bit(word.bit(i)))
            .collect();
        let out = self.word_op(WordOp::Slice(word, first, mask));
        self.bit_view(out, bits);
        out
    }
    pub fn and(&mut self, a: Word, b: Word) -> Word {
        if a == b {
            return a;
        }
        if let (Source::Constant(x), Source::Constant(y)) = (a.0, b.0) {
            return Word::constant(x & y);
        }
        let masked = match (a.0, b.0) {
            (Source::Constant(m), _) => Some((m, b)),
            (_, Source::Constant(m)) => Some((m, a)),
            _ => None,
        };
        if let Some((mask, w)) = masked {
            if mask == 0 {
                return Word::constant(0);
            }
            if mask == u64::MAX {
                return w;
            }
            let bits = (0..64)
                .map(|i| {
                    if mask >> i & 1 != 0 {
                        self.checks.linear_bit(w.bit(i))
                    } else {
                        AffineBit::default()
                    }
                })
                .collect();
            let out = self.word_op(WordOp::And(a, b));
            self.bit_view(out, bits);
            return out;
        }
        let out = self.word_op(WordOp::And(a, b));
        for i in 0..64 {
            self.assert_bit_product(a.bit(i), b.bit(i), out.bit(i));
        }
        out
    }
    /// Broadcast a bit and AND the mask with a word. Constant data is affine wiring.
    pub fn mask(&mut self, bit: Bit, value: Word) -> Word {
        if let Source::Constant(v) = bit.word.0 {
            return if v >> bit.index & 1 == 0 {
                Word::constant(0)
            } else {
                value
            };
        }
        if value == Word::constant(0) {
            return value;
        }
        let out = self.word_op(WordOp::Mask(bit, value));
        if let Source::Constant(v) = value.0 {
            let gate = self.checks.linear_bit(bit);
            self.bit_view(
                out,
                (0..64)
                    .map(|i| {
                        if v >> i & 1 == 1 {
                            gate.clone()
                        } else {
                            AffineBit::default()
                        }
                    })
                    .collect(),
            );
            if bit.index == 0 && self.width(bit.word) == 1 {
                let native = self.checks.native_word(bit.word).scale(E::new(v, 0));
                let binding = &mut self.checks.bindings[out.register()];
                binding.native = native;
                binding.bind_bits = false;
            }
        } else {
            for i in 0..64 {
                self.assert_bit_product(bit, value.bit(i), out.bit(i));
            }
        }
        out
    }
    pub fn decode(&mut self, index: Word, bits: u8) -> Selector {
        assert!(bits <= 6);
        self.assert_unsigned(index, bits);
        let len = 1usize << bits;
        let flags = self.word_op(WordOp::Decode(index, (len - 1) as u64));
        self.assert_unsigned(flags, len as u8);
        let mut parity = AffineBit::constant(true);
        for i in 0..len {
            let flag = self.checks.linear_bit(flags.bit(i as u8));
            parity = parity.xor(flag.clone());
            for j in 0..bits {
                let off = self
                    .checks
                    .linear_bit(index.bit(j))
                    .xor(AffineBit::constant(i >> j & 1 != 0));
                self.checks.bit_row(flag.clone(), off, AffineBit::default());
            }
        }
        self.checks.zero_bit(parity);
        Selector { index, flags, len }
    }
    pub fn lookup(&mut self, selector: Selector, table: &[u64]) -> Word {
        assert_eq!(selector.len, table.len());
        if table.iter().all(|&v| v == table[0]) {
            return Word::constant(table[0]);
        }
        let width = (64 - table.iter().copied().fold(0, |v, x| v | x).leading_zeros()) as u8;
        let bits = (0..width)
            .map(|i| {
                table
                    .iter()
                    .enumerate()
                    .filter(|(_, v)| *v >> i & 1 != 0)
                    .fold(AffineBit::default(), |acc, (j, _)| {
                        acc.xor(self.checks.linear_bit(selector.flags.bit(j as u8)))
                    })
            })
            .collect();
        let i = self.reserve(1).start;
        self.code
            .push(Instruction::Lookup(i, selector.index, table.to_vec()));
        let out = Word::slot(i);
        self.bit_view(out, bits);
        out
    }
    /// Gives a product one packed witness bit. Its operands can come from different words and lanes.
    pub fn and_bits(&mut self, a: Bit, b: Bit) -> Bit {
        if a == b {
            return a;
        }
        for (x, y) in [(a, b), (b, a)] {
            if let Source::Constant(c) = x.word.0 {
                return if c >> x.index & 1 == 0 {
                    Word::constant(0).bit(0)
                } else {
                    y
                };
            }
        }
        let (word, index) = match self.bit_cursor {
            Some(p) => p,
            None => (Word::slot(self.reserve(1).start), 0),
        };
        self.bit_cursor = (index < 63).then_some((word, index + 1));
        let out = word.bit(index);
        self.code.push(Instruction::BitAnd(out, a, b));
        self.assert_bit_product(a, b, out);
        out
    }
    pub fn assert_bit_product(&mut self, a: Bit, b: Bit, result: Bit) {
        self.checks.bit_row(
            self.checks.linear_bit(a),
            self.checks.linear_bit(b),
            self.checks.linear_bit(result),
        );
    }
    pub fn assert_bit_eq(&mut self, a: Bit, b: Bit) {
        self.checks
            .zero_bit(self.checks.linear_bit(a).xor(self.checks.linear_bit(b)));
    }
    /// Pack a statically selected set of bits, low first. High bits are zero.
    pub fn pack_bits(&mut self, bits: &[Bit]) -> Word {
        assert!(bits.len() <= 64);
        if let Some(first) = bits.first()
            && bits.iter().enumerate().all(|(i, b)| {
                b.word == first.word && usize::from(b.index) == usize::from(first.index) + i
            })
        {
            return self.slice(first.word, first.index, bits.len() as u8);
        }
        if bits.iter().all(|b| matches!(b.word.0, Source::Constant(_))) {
            return Word::constant(
                bits.iter()
                    .enumerate()
                    .fold(0, |v, (i, b)| v | (b.read(&[]) << i)),
            );
        }
        let sources = bits.iter().map(|&b| self.checks.linear_bit(b)).collect();
        let i = self.reserve(1).start;
        self.code.push(Instruction::Pack(i, bits.to_vec()));
        let out = Word::slot(i);
        self.bit_view(out, sources);
        out
    }
    pub fn assert_unsigned(&mut self, word: Word, bits: u8) {
        assert!(bits <= 64);
        let old = match word.0 {
            Source::Constant(v) => (64 - v.leading_zeros()) as u8,
            Source::Register(i) => self.checks.bindings[i as usize].unsigned_bits,
        };
        for i in bits..old {
            self.checks.zero_bit(self.checks.linear_bit(word.bit(i)));
        }
        // Only later expressions may use the newly proved zero high bits.
        if let Source::Register(i) = word.0 {
            self.checks.bindings[i as usize].unsigned_bits = old.min(bits);
        }
    }
    /// Check a canonical, non-overflowing u32 sum using the carry encoded by the three words.
    pub fn assert_add32(&mut self, a: Word, b: Word, sum: Word) {
        self.assert_add(a, b, sum, 32);
    }
    /// Check unsigned addition in a bounded number of bits, including the final carry.
    pub fn assert_add(&mut self, a: Word, b: Word, sum: Word, width: u8) {
        assert!((1..=64).contains(&width));
        for w in [a, b, sum] {
            self.assert_unsigned(w, width);
        }
        let carry = |checks: &Checks, i| {
            checks
                .linear_bit(a.bit(i))
                .xor(checks.linear_bit(b.bit(i)))
                .xor(checks.linear_bit(sum.bit(i)))
        };
        self.checks.zero_bit(carry(&self.checks, 0));
        for i in 0..width {
            let c = carry(&self.checks, i);
            let next = if i + 1 == width {
                AffineBit::default()
            } else {
                carry(&self.checks, i + 1)
            };
            self.checks.bit_row(
                self.checks.linear_bit(a.bit(i)).xor(c.clone()),
                self.checks.linear_bit(b.bit(i)).xor(c.clone()),
                next.xor(c),
            );
        }
    }
    /// Unsigned machine-word addition with an explicit, non-overflowing result width.
    pub fn add_bounded(&mut self, a: Word, b: Word, width: u8) -> Word {
        let out = self.word_op(WordOp::Add(a, b));
        self.assert_add(a, b, out, width);
        out
    }
    pub fn add32(&mut self, a: Word, b: Word) -> Word {
        let out = self.word_op(WordOp::Add32(a, b));
        self.assert_add32(a, b, out);
        out
    }
    pub fn mul64(&mut self, a: Word, b: Word) -> Word {
        match (a.0, b.0) {
            (Source::Constant(0), _) | (_, Source::Constant(0)) => return Word::constant(0),
            (Source::Constant(1), _) => return b,
            (_, Source::Constant(1)) => return a,
            (Source::Constant(x), Source::Constant(y)) => return Word::constant((K(x) * K(y)).0),
            _ => {}
        }
        let out = self.word_op(WordOp::Mul64(a, b));
        self.assert_mul64(a, b, out);
        out
    }
    pub fn assert_mul64(&mut self, a: Word, b: Word, result: Word) {
        self.checks
            .fields
            .push([a, b, result].map(|w| self.checks.native_word(w).0));
    }
    pub fn mul128(&mut self, a: [Word; 2], b: [Word; 2]) -> [Word; 2] {
        let zero = Word::constant(0);
        let one = [Word::constant(1), zero];
        if a == [zero; 2] || b == [zero; 2] {
            return [zero; 2];
        }
        if a == one {
            return b;
        }
        if b == one {
            return a;
        }
        if a[1] == zero && b[1] == zero {
            return [self.mul64(a[0], b[0]), zero];
        }
        if let (
            [Source::Constant(x), Source::Constant(y)],
            [Source::Constant(z), Source::Constant(t)],
        ) = (a.map(|w| w.0), b.map(|w| w.0))
        {
            let value = E::new(x, y) * E::new(z, t);
            return [Word::constant(value.c0), Word::constant(value.c1)];
        }
        let i = self.reserve(2).start;
        self.code.push(Instruction::Mul128(i, a, b));
        let out = [Word::slot(i), Word::slot(i + 1)];
        self.assert_mul128(a, b, out);
        out
    }
    pub fn assert_mul128(&mut self, a: [Word; 2], b: [Word; 2], result: [Word; 2]) {
        self.checks
            .fields
            .push([a, b, result].map(|x| self.checks.native_pair(x).0));
    }
    /// New advice words have no defining constraints. The coordinator sees only the requested context.
    pub fn advice(&mut self, site: &'static str, context: &[Word], count: usize) -> Vec<Word> {
        let dest = self.reserve(count);
        self.code
            .push(Instruction::Advice(site, context.to_vec(), dest.clone()));
        dest.map(Word::slot).collect()
    }
    pub(crate) fn static_advice<const I: usize, const O: usize>(
        &mut self,
        name: &'static str,
        source: &'static str,
        inputs: [Word; I],
    ) -> [Word; O] {
        let dest = self.reserve(O);
        let outputs = std::array::from_fn(|i| Word::slot(dest.start + i));
        self.code
            .push(Instruction::StaticAdvice(name, source, inputs.into(), dest));
        outputs
    }
    pub fn call(&mut self, target: Word, args: &[Word], results: usize) -> Vec<Word> {
        let dest = self.reserve(results);
        self.code
            .push(Instruction::Call(target, args.to_vec(), dest.clone()));
        let results: Vec<_> = dest.map(Word::slot).collect();
        self.call_port(target, args, &results);
        results
    }
    /// Bind a known return value directly in the call tuple. The callee still runs.
    pub fn assert_call(&mut self, target: Word, args: &[Word], expected: &[Word]) {
        let dest = self.reserve(expected.len());
        self.code
            .push(Instruction::Call(target, args.to_vec(), dest));
        self.call_port(target, args, expected);
    }
    fn call_port(&mut self, target: Word, args: &[Word], results: &[Word]) {
        let mut tuple = vec![Word::constant(0), target];
        tuple.extend_from_slice(args);
        tuple.extend_from_slice(results);
        self.checks.left.push(tuple);
    }
    pub fn left_mat(&mut self, words: &[Word]) {
        self.checks.left.push(words.to_vec());
    }
    pub fn right_mat(&mut self, words: &[Word]) {
        self.checks.right.push(words.to_vec());
    }
    pub fn assert_field_eq(&mut self, a: [Word; 2], b: [Word; 2]) {
        self.field_zero(self.checks.native_pair(a).add(&self.checks.native_pair(b)));
    }
    pub fn send(&mut self, tag: u64, data: &[Word]) {
        self.checks.left.push(
            std::iter::once(Word::constant(tag))
                .chain(data.iter().copied())
                .collect(),
        );
    }
    pub fn receive(&mut self, tag: u64, data: &[Word]) {
        self.checks.right.push(
            std::iter::once(Word::constant(tag))
                .chain(data.iter().copied())
                .collect(),
        );
    }
    /// Include an ordinary call receipt binding this component's ID, inputs and outputs.
    pub fn finish(self, outputs: &[Word]) -> Definition {
        self.definition(outputs, true)
    }
    /// The definition supplies all its own permutation ports.
    pub fn finish_permutation(self, outputs: &[Word]) -> Definition {
        self.definition(outputs, false)
    }
    fn definition(self, outputs: &[Word], callable: bool) -> Definition {
        Definition {
            body: self,
            outputs: outputs.to_vec(),
            callable,
        }
    }
}

#[cfg(feature = "prover")]
impl Kernel {
    pub(crate) fn component_id(&self) -> u32 {
        self.id
    }
}
