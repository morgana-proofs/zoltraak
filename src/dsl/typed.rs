//! Interfaces for typed component definitions and emitted witness programs.
//!
//! The recursion target is Zoltraak master at fa27cf4: recursive child
//! verification, one joint fold of program-tensor and Keccak-matrix claims,
//! and a final decision on the two carried openings.

pub use zoltraak_dsl_macros::component;
pub use super::native::{NativeDefinition, NativeWitness};
pub use super::registry::{ComponentDefinition, ComponentId, ComponentRegistry, RegisteredComponent, RegistryEntry, Target, component_word, linked_component_id};
pub use crate::{component_registry, id, literal_id, native_witness, program_registry};

pub trait CircuitConfig<const WORD_BITS: usize> {
    type BitValue;
    type WordValue;
    type FieldValue;
    type Subcircuit;
}

/// The constant-word constructor used when lowering a symbolic component ID.
pub trait ComponentWord {
    fn constant_component_id(id: usize) -> Self;
}

pub trait RcsBuilder<const WORD_BITS: usize> {
    type Config: CircuitConfig<WORD_BITS>;
    type Program;
    type Error;

    #[track_caller]
    fn component(
        &mut self,
        name: &str,
        definition: &impl Component<WORD_BITS, Self::Config>,
    ) -> Result<u32, Self::Error>;

    fn finish(self, entry: u32) -> Result<Self::Program, Self::Error>;
}

pub trait Component<const WORD_BITS: usize, C: CircuitConfig<WORD_BITS>> {
    const ID: &'static str = "";
    const SYMBOL: &'static str = "";
    const PINNED_ID: Option<usize> = None;

    fn input_word_count(&self) -> usize;
    fn build<'scope>(&self, builder: &mut impl ComponentBuilder<'scope, WORD_BITS, C>);

    /// Keep a native word frame when the component only forwards packed words.
    fn word_frame(&self) -> bool {
        false
    }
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
    type WordCell: ComponentWord + Copy + 'scope;
    type BitCell: Copy + 'scope;
    type FieldCell: 'scope;
    type AffineWord: 'scope;
    type FieldExpr: 'scope;
    type Selector: 'scope;

    // Inputs, constants, and permutation ports

    fn input_words<const N: usize>(&mut self) -> [Self::WordCell; N];
    fn input_bits<const N: usize>(&mut self) -> [Self::BitCell; N];
    fn input_fields<const N: usize>(&mut self) -> [Self::FieldCell; N];

    /// Inline a reusable local circuit into an aligned, padded frame block.
    fn subcircuit<const I: usize, const O: usize>(
        &mut self,
        circuit: &C::Subcircuit,
        arguments: [&Self::WordCell; I],
    ) -> [Self::WordCell; O];

    fn constant_words<const N: usize>(&mut self, values: [C::WordValue; N]) -> [Self::WordCell; N];
    fn constant_bits<const N: usize>(&mut self, values: [C::BitValue; N]) -> [Self::BitCell; N];
    fn constant_fields<const N: usize>(&mut self, values: [C::FieldValue; N]) -> [Self::FieldCell; N];

    /// Exposes logical words for port lowering.
    fn affine_words<const N: usize>(&mut self, words: [&Self::WordCell; N]) -> [Self::AffineWord; N];

    fn left_mat(&mut self, words: &[Self::AffineWord]);
    fn right_mat(&mut self, words: &[Self::AffineWord]);

    fn send_tagged(&mut self, tag: C::WordValue, words: &[&Self::WordCell]);
    fn receive_tagged(&mut self, tag: C::WordValue, words: &[&Self::WordCell]);

    /// Schedules a callee and records its arguments and results in the left tuple.
    fn call<const N: usize>(
        &mut self,
        target: &Self::WordCell,
        arguments: &[Self::WordCell],
    ) -> [Self::WordCell; N];

    fn assert_call(
        &mut self,
        target: &Self::WordCell,
        arguments: &[Self::WordCell],
        expected: &[Self::WordCell],
    );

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

    /// Calls a compiled witness function. Constrain the returned cells where needed.
    fn static_advice<const I: usize, const O: usize>(
        &mut self,
        advice: Advice<I, O>,
        inputs: [&Self::WordCell; I],
    ) -> [Self::WordCell; O];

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

    fn rotate_words_left<const N: usize>(
        &mut self, words: [&Self::WordCell; N], amount: u32,
    ) -> [Self::WordCell; N];

    /// Extracts a little-endian bit range, as a new packed word.
    fn slice_words<const N: usize>(
        &mut self, words: [&Self::WordCell; N], first: u8, width: u8,
    ) -> [Self::WordCell; N];

    fn mask_words<const N: usize>(
        &mut self, flags: [&Self::BitCell; N], words: [&Self::WordCell; N],
    ) -> [Self::WordCell; N];

    /// Adds unsigned words and constrains each sum to fit in `width` bits.
    fn add_words_bounded<const N: usize>(
        &mut self, left: [&Self::WordCell; N], right: [&Self::WordCell; N], width: u8,
    ) -> [Self::WordCell; N];

    fn add_words32<const N: usize>(
        &mut self, left: [&Self::WordCell; N], right: [&Self::WordCell; N],
    ) -> [Self::WordCell; N];

    fn mul_base_words<const N: usize>(
        &mut self, left: [&Self::WordCell; N], right: [&Self::WordCell; N],
    ) -> [Self::WordCell; N];

    fn assert_base_word_products<const N: usize>(
        &mut self, left: [&Self::WordCell; N], right: [&Self::WordCell; N], results: [&Self::WordCell; N],
    );

    fn assert_word_sums<const N: usize>(
        &mut self, left: [&Self::WordCell; N], right: [&Self::WordCell; N],
        sums: [&Self::WordCell; N], width: u8,
    );

    fn assert_words_unsigned<const N: usize>(&mut self, words: [&Self::WordCell; N], width: u8);

    /// Decodes each index into a one-hot table selector, up to six index bits.
    fn decode_words<const N: usize>(
        &mut self, words: [&Self::WordCell; N], bits: u8,
    ) -> [Self::Selector; N];

    fn lookup_words<const N: usize>(
        &mut self, selectors: [&Self::Selector; N], table: &[C::WordValue],
    ) -> [Self::WordCell; N];

    /// Projects the packed one-hot word of each selector.
    fn selector_words<const N: usize>(&mut self, selectors: [&Self::Selector; N]) -> [Self::WordCell; N];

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

    fn assert_bit_products<const N: usize>(
        &mut self, left: [&Self::BitCell; N], right: [&Self::BitCell; N], results: [&Self::BitCell; N],
    );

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

    /// Builds an affine field expression over packed base-field words.
    fn affine_field(
        &mut self, constant: C::FieldValue, terms: &[(&Self::WordCell, C::FieldValue)],
    ) -> Self::FieldExpr;

    fn field_expression(&mut self, value: &Self::FieldCell) -> Self::FieldExpr;
    fn add_field_expr(&mut self, left: Self::FieldExpr, right: &Self::FieldExpr) -> Self::FieldExpr;
    fn scale_field_expr(&mut self, value: Self::FieldExpr, factor: C::FieldValue) -> Self::FieldExpr;
    fn mul_field_expr(&mut self, left: Self::FieldExpr, right: Self::FieldExpr) -> Self::FieldExpr;
    fn assert_field_expr_zero(&mut self, value: Self::FieldExpr);
    fn assert_field_expr_nonzero(&mut self, value: Self::FieldExpr);
    fn assert_field_product(&mut self, left: Self::FieldExpr, right: Self::FieldExpr, result: Self::FieldExpr);
    fn field_expr_to_words(&mut self, value: &Self::FieldExpr) -> Vec<Self::WordCell>;

    // Constrained adapters

    fn word_bit(&mut self, word: &Self::WordCell, index: u8) -> Self::BitCell;

    /// Projects words into bit cells, least significant bit first.
    fn word2bits<const N: usize>(
        &mut self,
        words: [&Self::WordCell; N],
    ) -> [[Self::BitCell; WORD_BITS]; N];

    fn bits2word<const N: usize>(
        &mut self,
        bits: [[&Self::BitCell; WORD_BITS]; N],
    ) -> [Self::WordCell; N];

    fn pack_bits(&mut self, bits: &[&Self::BitCell]) -> Self::WordCell;

    /// Decodes the circuit config's field representation from packed words.
    fn words2field(&mut self, words: &[Self::WordCell]) -> Self::FieldCell;

    /// Writes the canonical packed representation of a field wire.
    fn field2words(&mut self, field: &Self::FieldCell) -> Vec<Self::WordCell>;
}

/// A fixed-arity witness function declared with [`crate::witness_advice`].
#[derive(Clone, Copy)]
pub struct Advice<const I: usize, const O: usize> {
    name: &'static str,
    source: &'static str,
}

impl<const I: usize, const O: usize> Advice<I, O> {
    #[doc(hidden)]
    pub const fn from_source(name: &'static str, source: &'static str) -> Self {
        Self { name, source }
    }
}

/// Defines a witness function whose body is included in the emitted Rust module.
/// Use paths available to the emitted module for any dependencies of the body.
///
/// ```
/// rcs::witness_advice! {
///     fn low_bit(input: [u64; 1]) -> [u64; 1] {
///         [input[0] & 1]
///     }
/// }
/// ```
#[macro_export]
macro_rules! witness_advice {
    ($vis:vis fn $name:ident($args:ident: [u64; $inputs:literal]) -> [u64; $outputs:literal] $body:block) => {
        #[allow(non_upper_case_globals)]
        $vis const $name: $crate::dsl::typed::Advice<{ $inputs }, { $outputs }> = {
            let _: fn([u64; $inputs]) -> [u64; $outputs] = {
                fn $name($args: [u64; $inputs]) -> [u64; $outputs] $body
                $name
            };
            $crate::dsl::typed::Advice::from_source(
                stringify!($name),
                stringify!(fn $name($args: [u64; $inputs]) -> [u64; $outputs] $body),
            )
        };
    };
}


#[path = "typed_backend.rs"]
mod backend;

pub use backend::{CompiledComponent, Compiler, Config, Interpreter, Program};
pub(crate) use backend::{PackedWords, Scope, Word, lower_component, lower_with};

#[doc(hidden)]
#[track_caller]
pub fn lower_registered_component(component: &impl Component<64, Config>) -> super::Definition {
    lower_component(component).expect("valid registered component definition")
}

pub use super::scheduler;
