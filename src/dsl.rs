//! Traits for component descriptions and their witness execution graphs.

pub trait RcsBuilder<const WORD_BITS: usize> {
    type Built: BuiltComponent<WORD_BITS>;

    fn component(&mut self, definition: &impl Component<WORD_BITS>) -> Self::Built;
}

pub trait Component<const WORD_BITS: usize> {
    fn build<'scope>(&self, builder: &mut impl ComponentBuilder<'scope, WORD_BITS>);
}

pub trait BuiltComponent<const WORD_BITS: usize> {
    type Matrix;
    type Generator: WitnessGenerator<WORD_BITS>;

    fn left_mat(&self) -> &Self::Matrix;
    fn right_mat(&self) -> &Self::Matrix;
    fn witness_generator(&self) -> &Self::Generator;
}

pub trait WitnessGenerator<const WORD_BITS: usize> {
    type Inputs;
    type Witness: GeneratedWitness;
    type Error;

    /// Evaluates the component's DAG for a single instance.
    fn generate(&self, inputs: &Self::Inputs) -> Result<Self::Witness, Self::Error>;
}

pub trait GeneratedWitness {
    type Committed;
    type Intermediate;
    type MatrixImage;

    fn committed(&self) -> &Self::Committed;
    fn intermediate(&self) -> &Self::Intermediate;
    fn left_image(&self) -> &Self::MatrixImage;
    fn right_image(&self) -> &Self::MatrixImage;
}

/// Cell handles, witness references, and matrix sources are scoped to the component.
pub trait ComponentBuilder<'scope, const WORD_BITS: usize> {
    type WordValue;
    type BitValue;
    type WordCell: 'scope;
    type BitCell: 'scope;
    /// The XOR of a Boolean constant and a sparse set of committed witness bits.
    type AffineBit: 'scope;
    /// A word of affine bits, with room for packed witness slots and constants.
    type AffineWord: 'scope;

    // Core operations

    /// Commits the cells and returns affine references to their packed slots.
    fn witness_words<const N: usize>(&mut self, cells: [&Self::WordCell; N]) -> [Self::AffineWord; N];
    fn witness_bits<const N: usize>(&mut self, cells: [&Self::BitCell; N]) -> [Self::AffineBit; N];

    fn constant_words<const N: usize>(&mut self, values: [Self::WordValue; N]) -> [Self::WordCell; N];
    fn constant_bits<const N: usize>(&mut self, values: [Self::BitValue; N]) -> [Self::BitCell; N];

    /// Records an outgoing tuple and schedules its packed image in the witness DAG.
    fn left_mat(&mut self, words: &[Self::AffineWord]);

    /// Records an incoming tuple and schedules its packed image in the witness DAG.
    fn right_mat(&mut self, words: &[Self::AffineWord]);

    // Computation operations

    fn input_words<const N: usize>(&mut self) -> [Self::WordCell; N];
    fn input_bits<const N: usize>(&mut self) -> [Self::BitCell; N];

    fn xor_words<const N: usize>(
        &mut self,
        left: [&Self::WordCell; N],
        right: [&Self::WordCell; N],
    ) -> [Self::WordCell; N];

    fn xor_bits<const N: usize>(
        &mut self,
        left: [&Self::BitCell; N],
        right: [&Self::BitCell; N],
    ) -> [Self::BitCell; N];

    fn and_words<const N: usize>(
        &mut self,
        left: [&Self::WordCell; N],
        right: [&Self::WordCell; N],
    ) -> [Self::WordCell; N];

    fn and_bits<const N: usize>(
        &mut self,
        left: [&Self::BitCell; N],
        right: [&Self::BitCell; N],
    ) -> [Self::BitCell; N];

    /// Adds a custom DAG node with explicit inputs. Runs during witness generation.
    fn compute_words<const I: usize, const O: usize>(
        &mut self,
        inputs: [&Self::WordCell; I],
        compute: impl Fn([&Self::WordValue; I]) -> [Self::WordValue; O] + 'static,
    ) -> [Self::WordCell; O];

    // Adapter operations

    /// Projects DAG words into bit cells, least significant bit first.
    fn word2bits<const N: usize>(
        &mut self,
        words: [&Self::WordCell; N],
    ) -> [[Self::BitCell; WORD_BITS]; N];

    fn bits2word<const N: usize>(
        &mut self,
        bits: [[&Self::BitCell; WORD_BITS]; N],
    ) -> [Self::WordCell; N];

    fn affine_word2bits<const N: usize>(
        &mut self,
        words: [&Self::AffineWord; N],
    ) -> [[Self::AffineBit; WORD_BITS]; N];

    /// Creates constant words for matrix tuples without allocating witness slots.
    fn constant_affine_words<const N: usize>(
        &mut self,
        values: [Self::WordValue; N],
    ) -> [Self::AffineWord; N];

    /// XORs each list of affine terms with its corresponding constant.
    fn affine_bits<const N: usize>(
        &mut self,
        constants: [bool; N],
        terms: [&[Self::AffineBit]; N],
    ) -> [Self::AffineBit; N];

    /// Packs affine bits into words, least significant bit first.
    fn affine_bits2word<const N: usize>(
        &mut self,
        rows: [[Self::AffineBit; WORD_BITS]; N],
    ) -> [Self::AffineWord; N];
}
