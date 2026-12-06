//! Interfaces for typed component definitions and emitted witness programs.
//!
//! The recursion target is Zoltraak master at fa27cf4: recursive child
//! verification, one joint fold of program-tensor and Keccak-matrix claims,
//! and a final decision on the two carried openings.

pub trait CircuitConfig<const WORD_BITS: usize> {
    type BitValue;
    type WordValue;
    type FieldValue;
}

pub trait RcsBuilder<const WORD_BITS: usize> {
    type Config: CircuitConfig<WORD_BITS>;
    type Program;
    type Error;

    fn component(
        &mut self,
        name: &str,
        definition: &impl Component<WORD_BITS, Self::Config>,
    ) -> Result<u32, Self::Error>;

    fn finish(self, entry: u32) -> Result<Self::Program, Self::Error>;
}

pub trait Component<const WORD_BITS: usize, C: CircuitConfig<WORD_BITS>> {
    fn input_word_count(&self) -> usize;
    fn build<'scope>(&self, builder: &mut impl ComponentBuilder<'scope, WORD_BITS, C>);
}

pub trait BuiltComponent {
    type Relation;
    type Matrix;
    type WitnessProgram: WitnessProgram;

    fn relation(&self) -> &Self::Relation;
    fn left_mat(&self) -> &Self::Matrix;
    fn right_mat(&self) -> &Self::Matrix;
    fn witness_program(&self) -> &Self::WitnessProgram;
}

pub trait WitnessProgram {
    type Error;

    /// Emits a Rust module for the separate witness crate, including the
    /// frame projection selected during relation and port lowering.
    fn emit_rust(&self, out: &mut impl std::io::Write) -> Result<(), Self::Error>;
}

/// Executes a witness program. Intermediate cells are internal to a run.
pub trait WitnessGenerator<const WORD_BITS: usize, C: CircuitConfig<WORD_BITS>> {
    type Inputs: ?Sized;
    type Execution;
    type Error;

    /// Produces component outputs and committed witness frames.
    fn generate(&mut self, inputs: &Self::Inputs) -> Result<Self::Execution, Self::Error>;
}

/// Wire and affine handles carry an invariant brand for this component.
/// Lowering selects the committed columns from the constraints and ports.
pub trait ComponentBuilder<'scope, const WORD_BITS: usize, C: CircuitConfig<WORD_BITS>> {
    type WordCell: 'scope;
    type BitCell: 'scope;
    type FieldCell: 'scope;
    type AffineWord: 'scope;

    // Inputs, constants, and permutation ports

    fn input_words<const N: usize>(&mut self) -> [Self::WordCell; N];
    fn input_bits<const N: usize>(&mut self) -> [Self::BitCell; N];
    fn input_fields<const N: usize>(&mut self) -> [Self::FieldCell; N];

    fn constant_words<const N: usize>(&mut self, values: [C::WordValue; N]) -> [Self::WordCell; N];
    fn constant_bits<const N: usize>(&mut self, values: [C::BitValue; N]) -> [Self::BitCell; N];
    fn constant_fields<const N: usize>(&mut self, values: [C::FieldValue; N]) -> [Self::FieldCell; N];

    /// Exposes logical words for port lowering.
    fn affine_words<const N: usize>(&mut self, words: [&Self::WordCell; N]) -> [Self::AffineWord; N];

    fn left_mat(&mut self, words: &[Self::AffineWord]);
    fn right_mat(&mut self, words: &[Self::AffineWord]);

    /// Schedules a callee and records its arguments and results in the left tuple.
    fn call<const N: usize>(
        &mut self,
        target: &Self::WordCell,
        arguments: &[Self::WordCell],
    ) -> [Self::WordCell; N];

    /// Records this component's matching incoming call receipt.
    fn receive(&mut self, results: &[Self::WordCell]);

    /// Returns logical outputs without adding an ordinary call receipt.
    fn return_words(&mut self, results: &[Self::WordCell]);

    /// Requests a named witness-crate computation with word inputs and outputs.
    /// The returned cells need separate constraints wherever the relation relies on them.
    fn advice_words<const N: usize>(
        &mut self,
        site: &'static str,
        inputs: &[Self::WordCell],
    ) -> [Self::WordCell; N];

    // Constrained word operations

    fn xor_words<const N: usize>(
        &mut self,
        left: [&Self::WordCell; N],
        right: [&Self::WordCell; N],
    ) -> [Self::WordCell; N];

    fn and_words<const N: usize>(
        &mut self,
        left: [&Self::WordCell; N],
        right: [&Self::WordCell; N],
    ) -> [Self::WordCell; N];

    fn assert_words_equal(&mut self, left: &[Self::WordCell], right: &[Self::WordCell]);

    // Constrained bit operations

    fn xor_bits<const N: usize>(
        &mut self,
        left: [&Self::BitCell; N],
        right: [&Self::BitCell; N],
    ) -> [Self::BitCell; N];

    fn and_bits<const N: usize>(
        &mut self,
        left: [&Self::BitCell; N],
        right: [&Self::BitCell; N],
    ) -> [Self::BitCell; N];

    fn assert_bits_equal(&mut self, left: &[Self::BitCell], right: &[Self::BitCell]);

    // Constrained field operations

    fn add_fields<const N: usize>(
        &mut self,
        left: [&Self::FieldCell; N],
        right: [&Self::FieldCell; N],
    ) -> [Self::FieldCell; N];

    fn mul_fields<const N: usize>(
        &mut self,
        left: [&Self::FieldCell; N],
        right: [&Self::FieldCell; N],
    ) -> [Self::FieldCell; N];

    fn assert_fields_equal(&mut self, left: &[Self::FieldCell], right: &[Self::FieldCell]);

    // Constrained adapters

    /// Projects words into bit cells, least significant bit first.
    fn word2bits<const N: usize>(
        &mut self,
        words: [&Self::WordCell; N],
    ) -> [[Self::BitCell; WORD_BITS]; N];

    fn bits2word<const N: usize>(
        &mut self,
        bits: [[&Self::BitCell; WORD_BITS]; N],
    ) -> [Self::WordCell; N];

    /// Decodes the circuit config's field representation from packed words.
    fn words2field(&mut self, words: &[Self::WordCell]) -> Self::FieldCell;

    /// Writes the canonical packed representation of a field wire.
    fn field2words(&mut self, field: &Self::FieldCell) -> Vec<Self::WordCell>;
}

mod backend;

pub use backend::{CompiledComponent, Compiler, Config, Interpreter, Program};
