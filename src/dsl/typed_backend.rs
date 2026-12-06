//! A 64-bit backend using Zoltraak's relation lowering and witness linker.

use std::{array, io, marker::PhantomData};

use crate::{E, Error, description::Relation, dsl};

use super::{
    Advice, BuiltComponent, CircuitConfig, Component, ComponentBuilder, RcsBuilder, WitnessGenerator,
    WitnessProgram,
};

pub struct Config;

impl CircuitConfig<64> for Config {
    type BitValue = bool;
    type WordValue = u64;
    type FieldValue = E;
}

/// Collects component definitions in component-ID order.
#[derive(Default)]
pub struct Compiler {
    definitions: Vec<dsl::Definition>,
    names: Vec<String>,
}

impl RcsBuilder<64> for Compiler {
    type Config = Config;
    type Program = Program;
    type Error = Error;

    fn component(&mut self, name: &str, component: &impl Component<64, Config>) -> crate::Result<u32> {
        if name.is_empty()
            || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
            || self.names.iter().any(|existing| existing == name)
        {
            return Err(Error::Description("invalid or duplicate component name".into()));
        }
        let id = u32::try_from(self.definitions.len())
            .map_err(|_| Error::Description("too many components".into()))?;
        self.definitions.push(Scope::define(component)?);
        self.names.push(name.into());
        Ok(id)
    }

    fn finish(self, entry: u32) -> crate::Result<Program> {
        Ok(Program {
            linked: dsl::Program::compile(entry, self.definitions)?,
            names: self.names,
        })
    }
}

pub struct Program {
    linked: dsl::Program,
    names: Vec<String>,
}

impl Program {
    pub fn linked(&self) -> &dsl::Program {
        &self.linked
    }

    pub fn verifier(&self, profile: crate::verifier::Profile) -> crate::Result<crate::Verifier> {
        let program = crate::verifier::Program::from_rcs(&self.linked.source, profile)?;
        crate::Verifier::new(program)
    }

    /// Drive the staged interpreter with a host that supplies named advice.
    pub fn generator<F>(&self, entry: u32, advice: F) -> Interpreter<'_, F>
    where
        F: FnMut(u32, &'static str, &[u64], usize) -> crate::Result<Vec<u64>>,
    {
        Interpreter {
            program: self,
            entry,
            advice,
        }
    }

    pub fn component(&self, id: u32) -> Option<CompiledComponent<'_>> {
        self.linked
            .source
            .components
            .get(id as usize)
            .map(|component| CompiledComponent {
                component,
                program: self,
            })
    }

    pub fn witness_graph(&self, id: u32) -> crate::Result<dsl::WitnessGraph> {
        Ok(self.linked.kernel(id)?.witness_graph())
    }

    /// Emit a bounded contiguous group. Calls outside the group use the witness host.
    pub fn rust_witness(&self, range: std::ops::Range<u32>) -> crate::Result<String> {
        let names = self
            .names
            .get(range.start as usize..range.end as usize)
            .ok_or_else(|| Error::Description("unknown witness component range".into()))?;
        let names: Vec<_> = names.iter().map(String::as_str).collect();
        self.linked.rust_witness(range.start, &names)
    }
}

pub struct Interpreter<'a, F> {
    program: &'a Program,
    entry: u32,
    advice: F,
}

impl<F> WitnessGenerator<64, Config> for Interpreter<'_, F>
where
    F: FnMut(u32, &'static str, &[u64], usize) -> crate::Result<Vec<u64>>,
{
    type Inputs = [u64];
    type Execution = dsl::Execution;
    type Error = Error;

    fn generate(&mut self, inputs: &[u64]) -> crate::Result<dsl::Execution> {
        self.program
            .linked
            .run(self.entry, inputs, &mut self.advice)
    }
}

impl WitnessProgram for Program {
    type Error = Box<dyn std::error::Error>;

    fn emit_rust(&self, out: &mut impl io::Write) -> Result<(), Self::Error> {
        out.write_all(self.rust_witness(0..self.names.len() as u32)?.as_bytes())?;
        Ok(())
    }
}

pub struct CompiledComponent<'a> {
    component: &'a crate::Component,
    program: &'a Program,
}

impl BuiltComponent for CompiledComponent<'_> {
    type Relation = Relation;
    type Matrix = Vec<crate::description::Tuple>;
    type WitnessProgram = Program;

    fn relation(&self) -> &Self::Relation {
        &self.component.relation
    }

    fn left_mat(&self) -> &Self::Matrix {
        &self.component.left
    }

    fn right_mat(&self) -> &Self::Matrix {
        &self.component.right
    }

    fn witness_program(&self) -> &Self::WitnessProgram {
        self.program
    }
}

#[derive(Clone, Copy)]
pub struct Cell<'scope, T>(T, PhantomData<fn(&'scope ()) -> &'scope ()>);

impl<T> Cell<'_, T> {
    fn new(value: T) -> Self {
        Self(value, PhantomData)
    }
}

type Word<'scope> = Cell<'scope, dsl::Word>;
type Bit<'scope> = Cell<'scope, dsl::Bit>;
type Field<'scope> = Cell<'scope, [dsl::Word; 2]>;

struct Scope<'scope> {
    builder: dsl::Builder,
    input_count: usize,
    next_input: usize,
    outputs: Vec<dsl::Word>,
    callable: bool,
    finished: bool,
    error: Option<&'static str>,
    brand: PhantomData<fn(&'scope ()) -> &'scope ()>,
}

impl Scope<'_> {
    fn define(component: &impl Component<64, Config>) -> crate::Result<dsl::Definition> {
        let input_count = component.input_word_count();
        let mut scope = Scope {
            builder: dsl::Builder::new(input_count),
            input_count,
            next_input: 0,
            outputs: Vec::new(),
            callable: false,
            finished: false,
            error: None,
            brand: PhantomData,
        };
        component.build(&mut scope);
        if let Some(error) = scope.error {
            return Err(Error::Description(error.into()));
        }
        if scope.next_input != input_count {
            return Err(Error::Description("component input count mismatch".into()));
        }
        Ok(if scope.callable {
            scope.builder.finish(&scope.outputs)
        } else {
            scope.builder.finish_permutation(&scope.outputs)
        })
    }

    fn outputs(&mut self, results: &[Word<'_>], callable: bool) {
        if self.finished {
            self.error = Some("component outputs were declared twice");
        }
        self.finished = true;
        self.callable = callable;
        self.outputs = results.iter().map(|word| word.0).collect();
    }

    fn input(&mut self) -> dsl::Word {
        let index = self.next_input;
        self.next_input += 1;
        if index < self.input_count {
            self.builder.input(index)
        } else {
            self.error = Some("component input count mismatch");
            dsl::Word::constant(0)
        }
    }
}

impl<'scope> ComponentBuilder<'scope, 64, Config> for Scope<'scope> {
    type WordCell = Word<'scope>;
    type BitCell = Bit<'scope>;
    type FieldCell = Field<'scope>;
    type AffineWord = Word<'scope>;

    fn input_words<const N: usize>(&mut self) -> [Word<'scope>; N] {
        array::from_fn(|_| Cell::new(self.input()))
    }

    fn input_bits<const N: usize>(&mut self) -> [Bit<'scope>; N] {
        array::from_fn(|_| {
            let word = self.input();
            self.builder.assert_unsigned(word, 1);
            Cell::new(word.bit(0))
        })
    }

    fn input_fields<const N: usize>(&mut self) -> [Field<'scope>; N] {
        array::from_fn(|_| Cell::new([self.input(), self.input()]))
    }

    fn constant_words<const N: usize>(&mut self, values: [u64; N]) -> [Word<'scope>; N] {
        values.map(|value| Cell::new(dsl::Word::constant(value)))
    }

    fn constant_bits<const N: usize>(&mut self, values: [bool; N]) -> [Bit<'scope>; N] {
        values.map(|value| Cell::new(dsl::Word::constant(u64::from(value)).bit(0)))
    }

    fn constant_fields<const N: usize>(&mut self, values: [E; N]) -> [Field<'scope>; N] {
        values.map(|value| Cell::new([value.c0, value.c1].map(dsl::Word::constant)))
    }

    fn affine_words<const N: usize>(&mut self, words: [&Word<'scope>; N]) -> [Word<'scope>; N] {
        words.map(|word| *word)
    }

    fn left_mat(&mut self, words: &[Word<'scope>]) {
        self.builder.left_mat(&raw_words(words));
    }

    fn right_mat(&mut self, words: &[Word<'scope>]) {
        self.builder.right_mat(&raw_words(words));
    }

    fn call<const N: usize>(
        &mut self,
        target: &Word<'scope>,
        arguments: &[Word<'scope>],
    ) -> [Word<'scope>; N] {
        let words = self.builder.call(target.0, &raw_words(arguments), N);
        array::from_fn(|i| Cell::new(words[i]))
    }

    fn receive(&mut self, results: &[Word<'scope>]) {
        self.outputs(results, true);
    }

    fn return_words(&mut self, results: &[Word<'scope>]) {
        self.outputs(results, false);
    }

    fn advice_words<const N: usize>(
        &mut self,
        site: &'static str,
        inputs: &[Word<'scope>],
    ) -> [Word<'scope>; N] {
        let words = self.builder.advice(site, &raw_words(inputs), N);
        array::from_fn(|i| Cell::new(words[i]))
    }

    fn static_advice<const I: usize, const O: usize>(
        &mut self,
        advice: Advice<I, O>,
        inputs: [&Word<'scope>; I],
    ) -> [Word<'scope>; O] {
        let words = self.builder.static_advice(
            advice.name,
            advice.source,
            inputs.map(|word| word.0),
        );
        words.map(Cell::new)
    }

    fn xor_words<const N: usize>(
        &mut self,
        left: [&Word<'scope>; N],
        right: [&Word<'scope>; N],
    ) -> [Word<'scope>; N] {
        array::from_fn(|i| Cell::new(self.builder.xor(left[i].0, right[i].0)))
    }

    fn and_words<const N: usize>(
        &mut self,
        left: [&Word<'scope>; N],
        right: [&Word<'scope>; N],
    ) -> [Word<'scope>; N] {
        array::from_fn(|i| Cell::new(self.builder.and(left[i].0, right[i].0)))
    }

    fn assert_words_equal(&mut self, left: &[Word<'scope>], right: &[Word<'scope>]) {
        if left.len() != right.len() {
            self.error = Some("word equality arity mismatch");
        }
        for (a, b) in left.iter().zip(right) {
            for i in 0..64 {
                self.builder.assert_bit_eq(a.0.bit(i), b.0.bit(i));
            }
        }
    }

    fn xor_bits<const N: usize>(
        &mut self,
        left: [&Bit<'scope>; N],
        right: [&Bit<'scope>; N],
    ) -> [Bit<'scope>; N] {
        array::from_fn(|i| {
            let a = self.builder.pack_bits(&[left[i].0]);
            let b = self.builder.pack_bits(&[right[i].0]);
            Cell::new(self.builder.xor(a, b).bit(0))
        })
    }

    fn and_bits<const N: usize>(
        &mut self,
        left: [&Bit<'scope>; N],
        right: [&Bit<'scope>; N],
    ) -> [Bit<'scope>; N] {
        array::from_fn(|i| Cell::new(self.builder.and_bits(left[i].0, right[i].0)))
    }

    fn assert_bits_equal(&mut self, left: &[Bit<'scope>], right: &[Bit<'scope>]) {
        if left.len() != right.len() {
            self.error = Some("bit equality arity mismatch");
        }
        for (a, b) in left.iter().zip(right) {
            self.builder.assert_bit_eq(a.0, b.0);
        }
    }

    fn add_fields<const N: usize>(
        &mut self,
        left: [&Field<'scope>; N],
        right: [&Field<'scope>; N],
    ) -> [Field<'scope>; N] {
        array::from_fn(|i| Cell::new(array::from_fn(|j| self.builder.xor(left[i].0[j], right[i].0[j]))))
    }

    fn mul_fields<const N: usize>(
        &mut self,
        left: [&Field<'scope>; N],
        right: [&Field<'scope>; N],
    ) -> [Field<'scope>; N] {
        array::from_fn(|i| Cell::new(self.builder.mul128(left[i].0, right[i].0)))
    }

    fn assert_fields_equal(&mut self, left: &[Field<'scope>], right: &[Field<'scope>]) {
        if left.len() != right.len() {
            self.error = Some("field equality arity mismatch");
        }
        for (a, b) in left.iter().zip(right) {
            self.builder.assert_field_eq(a.0, b.0);
        }
    }

    fn word2bits<const N: usize>(&mut self, words: [&Word<'scope>; N]) -> [[Bit<'scope>; 64]; N] {
        words.map(|word| array::from_fn(|i| Cell::new(word.0.bit(i as u8))))
    }

    fn bits2word<const N: usize>(&mut self, bits: [[&Bit<'scope>; 64]; N]) -> [Word<'scope>; N] {
        bits.map(|bits| Cell::new(self.builder.pack_bits(&bits.map(|bit| bit.0))))
    }

    fn words2field(&mut self, words: &[Word<'scope>]) -> Field<'scope> {
        match words {
            [low, high] => Cell::new([low.0, high.0]),
            _ => {
                self.error = Some("extension field requires two words");
                Cell::new([dsl::Word::constant(0); 2])
            }
        }
    }

    fn field2words(&mut self, field: &Field<'scope>) -> Vec<Word<'scope>> {
        field.0.map(Cell::new).to_vec()
    }
}

fn raw_words(words: &[Word<'_>]) -> Vec<dsl::Word> {
    words.iter().map(|word| word.0).collect()
}
