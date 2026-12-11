//! A 64-bit backend using Zoltraak's relation lowering and witness linker.

use std::{array, io, marker::PhantomData};

use crate::{E, Error, dsl::field::Expr, description::Relation, dsl};

use super::{
    Advice, BuiltComponent, CircuitConfig, Component, ComponentBuilder, RcsBuilder, WitnessGenerator,
    WitnessProgram,
};

#[path = "typed_layout.rs"]
mod layout;
pub(crate) use layout::PackedWords;

pub struct Config;

impl CircuitConfig<64> for Config {
    type BitValue = bool;
    type WordValue = u64;
    type FieldValue = E;
    type Subcircuit = dsl::Subcircuit;
}

/// Collects component definitions in component-ID order.
#[derive(Default)]
pub struct Compiler {
    definitions: Vec<dsl::Definition>,
    names: Vec<String>,
    externals: Vec<dsl::External>,
}

impl Compiler {
    /// Registers a host-supplied component after the typed definitions.
    pub fn external(&mut self, external: dsl::External) -> crate::Result<u32> {
        let id = u32::try_from(self.definitions.len() + self.externals.len())
            .map_err(|_| Error::Description("too many components".into()))?;
        self.externals.push(external);
        Ok(id)
    }
}

impl RcsBuilder<64> for Compiler {
    type Config = Config;
    type Program = Program;
    type Error = Error;

    fn component(&mut self, name: &str, component: &impl Component<64, Config>) -> crate::Result<u32> {
        if !self.externals.is_empty() {
            return Err(Error::Description("register definitions before external components".into()));
        }
        if name.is_empty()
            || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
            || self.names.iter().any(|existing| existing == name)
        {
            return Err(Error::Description("invalid or duplicate component name".into()));
        }
        let id = u32::try_from(self.definitions.len())
            .map_err(|_| Error::Description("too many components".into()))?;
        self.definitions.push(lower_component(component)?);
        self.names.push(name.into());
        Ok(id)
    }

    fn finish(self, entry: u32) -> crate::Result<Program> {
        Ok(Program {
            linked: dsl::Program::compile_with_externals(entry, self.definitions, self.externals)?,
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

    /// Emit a compiled component instance with a private register cache.
    pub fn rust_cached_witness(&self, id: u32) -> crate::Result<String> {
        self.linked.kernel(id)?.rust_cached_witness()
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
    const fn new(value: T) -> Self {
        Self(value, PhantomData)
    }
}

pub(crate) type Word<'scope> = Cell<'scope, dsl::Word>;
impl super::ComponentWord for Word<'_> {
    fn constant_component_id(id: usize) -> Self {
        Self::constant(id as u64)
    }
}
pub(crate) type Bit<'scope> = Cell<'scope, dsl::Bit>;
type Field<'scope> = Cell<'scope, [dsl::Word; 2]>;
type FieldExpr<'scope> = Cell<'scope, Expr>;
pub(crate) type Selector<'scope> = Cell<'scope, dsl::Selector>;

impl<'scope> Word<'scope> {
    pub(crate) const fn constant(value: u64) -> Self {
        Cell::new(dsl::Word::constant(value))
    }

    pub(crate) fn bit(self, index: u8) -> Bit<'scope> {
        Cell::new(self.0.bit(index))
    }
}

pub(crate) struct Scope<'scope> {
    builder: dsl::Builder,
    input_count: usize,
    next_input: usize,
    outputs: Vec<dsl::Word>,
    callable: bool,
    finished: bool,
    error: Option<&'static str>,
    brand: PhantomData<fn(&'scope ()) -> &'scope ()>,
}

/// Adapts a typed definition to the existing application linker.
#[track_caller]
pub(crate) fn lower_component(component: &impl Component<64, Config>) -> crate::Result<dsl::Definition> {
    let definition = lower_with(component.input_word_count(), |scope| component.build(scope))?;
    Ok(if component.word_frame() { definition.word_frame() } else { definition })
}

#[track_caller]
pub(crate) fn lower_with(
    input_count: usize,
    build: impl for<'scope> FnOnce(&mut Scope<'scope>),
) -> crate::Result<dsl::Definition> {
    let mut scope = Scope::new(input_count);
    build(&mut scope);
    scope.finish()
}

impl Scope<'_> {
    #[track_caller]
    fn new(input_count: usize) -> Self {
        Self {
            builder: dsl::Builder::new(input_count),
            input_count,
            next_input: 0,
            outputs: Vec::new(),
            callable: false,
            finished: false,
            error: None,
            brand: PhantomData,
        }
    }

    fn finish(self) -> crate::Result<dsl::Definition> {
        if let Some(error) = self.error {
            return Err(Error::Description(error.into()));
        }
        if self.next_input != self.input_count {
            return Err(Error::Description("component input count mismatch".into()));
        }
        Ok(if self.callable {
            self.builder.finish(&self.outputs)
        } else {
            self.builder.finish_permutation(&self.outputs)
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

impl<'scope> Scope<'scope> {
    pub(crate) fn input_word_vec(&mut self, count: usize) -> Vec<Word<'scope>> {
        (0..count).map(|_| Cell::new(self.input())).collect()
    }

    fn call_words(
        &mut self,
        target: Word<'scope>,
        arguments: &[Word<'scope>],
        count: usize,
    ) -> Vec<Word<'scope>> {
        self.builder
            .call(target.0, &raw_words(arguments), count)
            .into_iter()
            .map(Cell::new)
            .collect()
    }

    pub(crate) fn advice_word_vec(
        &mut self,
        site: &'static str,
        inputs: &[Word<'scope>],
        count: usize,
    ) -> Vec<Word<'scope>> {
        self.builder
            .advice(site, &raw_words(inputs), count)
            .into_iter()
            .map(Cell::new)
            .collect()
    }

    fn field_limb(&mut self, value: &FieldExpr<'scope>, limb: usize) -> Word<'scope> {
        Cell::new(self.builder.field_limb(&value.0, limb))
    }

    pub(crate) fn send_words(&mut self, tag: u64, words: &[Word<'scope>]) {
        self.builder.send(tag, &raw_words(words));
    }

    pub(crate) fn receive_words(&mut self, tag: u64, words: &[Word<'scope>]) {
        self.builder.receive(tag, &raw_words(words));
    }
}

impl<'scope> ComponentBuilder<'scope, 64, Config> for Scope<'scope> {
    type WordCell = Word<'scope>;
    type BitCell = Bit<'scope>;
    type FieldCell = Field<'scope>;
    type AffineWord = Word<'scope>;
    type FieldExpr = FieldExpr<'scope>;
    type Selector = Selector<'scope>;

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

    fn subcircuit<const I: usize, const O: usize>(
        &mut self,
        circuit: &dsl::Subcircuit,
        arguments: [&Word<'scope>; I],
    ) -> [Word<'scope>; O] {
        assert_eq!(circuit.output_words(), O, "subcircuit output arity");
        self.builder
            .subcircuit(circuit, &arguments.map(|w| w.0))
            .into_iter()
            .map(Cell::new)
            .collect::<Vec<_>>()
            .try_into()
            .unwrap_or_else(|_| unreachable!("checked subcircuit output arity"))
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

    fn send_tagged(&mut self, tag: u64, words: &[&Word<'scope>]) {
        self.builder.send(tag, &words.iter().map(|word| word.0).collect::<Vec<_>>());
    }

    fn receive_tagged(&mut self, tag: u64, words: &[&Word<'scope>]) {
        self.builder.receive(tag, &words.iter().map(|word| word.0).collect::<Vec<_>>());
    }

    fn call<const N: usize>(
        &mut self,
        target: &Word<'scope>,
        arguments: &[Word<'scope>],
    ) -> [Word<'scope>; N] {
        let words = self.builder.call(target.0, &raw_words(arguments), N);
        array::from_fn(|i| Cell::new(words[i]))
    }

    fn assert_call(&mut self, target: &Word<'scope>, arguments: &[Word<'scope>], expected: &[Word<'scope>]) {
        self.builder.assert_call(target.0, &raw_words(arguments), &raw_words(expected));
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

    fn rotate_words_left<const N: usize>(&mut self, words: [&Word<'scope>; N], amount: u32) -> [Word<'scope>; N] {
        words.map(|word| Cell::new(self.builder.rotate_left(word.0, amount)))
    }

    fn slice_words<const N: usize>(&mut self, words: [&Word<'scope>; N], first: u8, width: u8) -> [Word<'scope>; N] {
        words.map(|word| Cell::new(self.builder.slice(word.0, first, width)))
    }

    fn mask_words<const N: usize>(&mut self, flags: [&Bit<'scope>; N], words: [&Word<'scope>; N]) -> [Word<'scope>; N] {
        array::from_fn(|i| Cell::new(self.builder.mask(flags[i].0, words[i].0)))
    }

    fn add_words_bounded<const N: usize>(
        &mut self, left: [&Word<'scope>; N], right: [&Word<'scope>; N], width: u8,
    ) -> [Word<'scope>; N] {
        array::from_fn(|i| Cell::new(self.builder.add_bounded(left[i].0, right[i].0, width)))
    }

    fn add_words32<const N: usize>(
        &mut self, left: [&Word<'scope>; N], right: [&Word<'scope>; N],
    ) -> [Word<'scope>; N] {
        array::from_fn(|i| Cell::new(self.builder.add32(left[i].0, right[i].0)))
    }

    fn mul_base_words<const N: usize>(
        &mut self, left: [&Word<'scope>; N], right: [&Word<'scope>; N],
    ) -> [Word<'scope>; N] {
        array::from_fn(|i| Cell::new(self.builder.mul64(left[i].0, right[i].0)))
    }

    fn assert_base_word_products<const N: usize>(
        &mut self, left: [&Word<'scope>; N], right: [&Word<'scope>; N], results: [&Word<'scope>; N],
    ) {
        for i in 0..N {
            self.builder.assert_mul64(left[i].0, right[i].0, results[i].0);
        }
    }

    fn assert_word_sums<const N: usize>(
        &mut self, left: [&Word<'scope>; N], right: [&Word<'scope>; N], sums: [&Word<'scope>; N], width: u8,
    ) {
        for i in 0..N {
            self.builder.assert_add(left[i].0, right[i].0, sums[i].0, width);
        }
    }

    fn assert_words_unsigned<const N: usize>(&mut self, words: [&Word<'scope>; N], width: u8) {
        for word in words {
            self.builder.assert_unsigned(word.0, width);
        }
    }

    fn decode_words<const N: usize>(&mut self, words: [&Word<'scope>; N], bits: u8) -> [Selector<'scope>; N] {
        words.map(|word| Cell::new(self.builder.decode(word.0, bits)))
    }

    fn lookup_words<const N: usize>(
        &mut self, selectors: [&Selector<'scope>; N], table: &[u64],
    ) -> [Word<'scope>; N] {
        selectors.map(|selector| Cell::new(self.builder.lookup(selector.0, table)))
    }

    fn selector_words<const N: usize>(&mut self, selectors: [&Selector<'scope>; N]) -> [Word<'scope>; N] {
        selectors.map(|selector| Cell::new(selector.0.flags))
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

    fn assert_bit_products<const N: usize>(
        &mut self, left: [&Bit<'scope>; N], right: [&Bit<'scope>; N], results: [&Bit<'scope>; N],
    ) {
        for i in 0..N {
            self.builder.assert_bit_product(left[i].0, right[i].0, results[i].0);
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

    fn affine_field(&mut self, constant: E, terms: &[(&Word<'scope>, E)]) -> FieldExpr<'scope> {
        Cell::new(terms.iter().fold(Expr::lit(constant), |expr, (word, coefficient)| {
            expr.add(&Expr::word(&word.0.raw()).scale(*coefficient))
        }))
    }

    fn field_expression(&mut self, value: &Field<'scope>) -> FieldExpr<'scope> {
        Cell::new(Expr::pair(&value.0.map(dsl::Word::raw)))
    }

    fn add_field_expr(&mut self, left: FieldExpr<'scope>, right: &FieldExpr<'scope>) -> FieldExpr<'scope> {
        Cell::new(left.0.add(&right.0))
    }

    fn scale_field_expr(&mut self, value: FieldExpr<'scope>, factor: E) -> FieldExpr<'scope> {
        Cell::new(value.0.scale(factor))
    }

    fn mul_field_expr(&mut self, left: FieldExpr<'scope>, right: FieldExpr<'scope>) -> FieldExpr<'scope> {
        Cell::new(self.builder.field_product(left.0, right.0))
    }

    fn assert_field_expr_zero(&mut self, value: FieldExpr<'scope>) {
        self.builder.field_zero(value.0);
    }

    fn assert_field_expr_nonzero(&mut self, value: FieldExpr<'scope>) {
        self.builder.require_nonzero(value.0);
    }

    fn assert_field_product(&mut self, left: FieldExpr<'scope>, right: FieldExpr<'scope>, result: FieldExpr<'scope>) {
        self.builder.assert_field_product(left.0, right.0, result.0);
    }

    fn field_expr_to_words(&mut self, value: &FieldExpr<'scope>) -> Vec<Word<'scope>> {
        (0..2).map(|limb| self.field_limb(value, limb)).collect()
    }

    fn word_bit(&mut self, word: &Word<'scope>, index: u8) -> Bit<'scope> {
        Cell::new(word.0.bit(index))
    }

    fn word2bits<const N: usize>(&mut self, words: [&Word<'scope>; N]) -> [[Bit<'scope>; 64]; N] {
        words.map(|word| array::from_fn(|i| Cell::new(word.0.bit(i as u8))))
    }

    fn bits2word<const N: usize>(&mut self, bits: [[&Bit<'scope>; 64]; N]) -> [Word<'scope>; N] {
        bits.map(|bits| Cell::new(self.builder.pack_bits(&bits.map(|bit| bit.0))))
    }

    fn pack_bits(&mut self, bits: &[&Bit<'scope>]) -> Word<'scope> {
        Cell::new(self.builder.pack_bits(&bits.iter().map(|bit| bit.0).collect::<Vec<_>>()))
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
