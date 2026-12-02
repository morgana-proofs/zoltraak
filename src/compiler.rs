//! Thin compilation of call ports, read-once inputs, and Spice timestamp checks.
//! Free witness bits remain mutable; the plan fills only derived auxiliary bits.

use crate::description::{AffineBit, Component, Layer, WordSource};

#[derive(Clone, Copy, Debug)]
pub struct Word(pub u32);

#[derive(Clone, Copy, Debug)]
pub struct Bits {
    pub start: u32,
    pub len: u32,
}
impl Bits {
    pub fn bit(self, i: u32) -> AffineBit {
        AffineBit::wire(self.start + i)
    }
    pub fn read(self, words: &[u64]) -> u64 {
        (0..self.len).fold(0, |v, i| {
            v | (((words[(self.start + i) as usize / 64] >> ((self.start + i) % 64)) & 1) << i)
        })
    }
    pub fn write(self, words: &mut [u64], value: u64) {
        for i in 0..self.len {
            set(words, self.start + i, (value >> i) & 1);
        }
    }
}
impl Word {
    pub fn bits(self) -> Bits {
        Bits {
            start: self.0 * 64,
            len: 64,
        }
    }
    pub fn low32(self) -> Bits {
        Bits {
            start: self.0 * 64,
            len: 32,
        }
    }
    pub fn source(self) -> WordSource {
        WordSource::Witness(self.0)
    }
}

impl AffineBit {
    pub fn wire(i: u32) -> Self {
        Self {
            constant: false,
            terms: vec![i],
        }
    }
    pub fn constant(value: bool) -> Self {
        Self {
            constant: value,
            terms: Vec::new(),
        }
    }
    pub fn xor(mut self, other: Self) -> Self {
        self.constant ^= other.constant;
        for term in other.terms {
            match self.terms.iter().position(|&i| i == term) {
                Some(i) => {
                    self.terms.swap_remove(i);
                }
                None => self.terms.push(term),
            }
        }
        self.terms.sort_unstable();
        self
    }
}

fn eval(row: &AffineBit, words: &[u64]) -> u64 {
    row.terms.iter().fold(row.constant as u64, |v, &i| {
        v ^ ((words[i as usize / 64] >> (i % 64)) & 1)
    })
}
fn set(words: &mut [u64], index: u32, bit: u64) {
    let word = &mut words[index as usize / 64];
    *word = (*word & !(1u64 << (index % 64))) | (bit << (index % 64));
}

/// Operands retained while generating a witness; absent on the native backend.
#[derive(Default)]
pub struct WitnessAux {
    #[cfg(feature = "flock")]
    pub(crate) operands: Option<[Vec<u64>; 2]>,
}

impl WitnessAux {
    /// Packed A*w and B*w captured during witness generation.
    #[cfg(feature = "flock")]
    pub fn operands(&self) -> Option<[&[u64]; 2]> {
        self.operands
            .as_ref()
            .map(|ab| ab.each_ref().map(Vec::as_slice))
    }
}

#[cfg(feature = "flock")]
enum CheckEmission {
    Linear(u32, AffineBit),
    Fixed(u32, bool),
}

enum Recipe {
    Product(u32, AffineBit, AffineBit),
    Linear(u32, AffineBit),
    Difference {
        out: Bits,
        a: Bits,
        b: Bits,
        strict: bool,
    },
    Increment {
        out: Bits,
        input: Bits,
    },
}

pub struct WitnessPlan {
    pub words: usize,
    pub input_words: usize,
    recipes: Vec<Recipe>,
    #[cfg(feature = "flock")]
    passthrough: Vec<u64>,
    #[cfg(feature = "flock")]
    emissions: Vec<CheckEmission>,
}
impl WitnessPlan {
    pub fn allocate(&self, arguments: &[u64]) -> Vec<u64> {
        assert_eq!(arguments.len(), self.input_words);
        let mut words = vec![0; self.words];
        words[..arguments.len()].copy_from_slice(arguments);
        words
    }
    pub fn complete(&self, words: &mut [u64]) {
        self.complete_inner(words, None);
    }

    /// Generate derived wires and retain the operands as they are evaluated.
    pub fn complete_retained(&self, words: &mut [u64]) -> WitnessAux {
        #[cfg(feature = "flock")]
        {
            let mut operands = [vec![0; self.words], vec![0; self.words]];
            self.complete_inner(words, Some(&mut operands));
            self.finish_operands(words, &mut operands);
            WitnessAux {
                operands: Some(operands),
            }
        }
        #[cfg(not(feature = "flock"))]
        {
            self.complete(words);
            WitnessAux::default()
        }
    }

    fn complete_inner(&self, words: &mut [u64], mut operands: Option<&mut [Vec<u64>; 2]>) {
        for recipe in &self.recipes {
            match recipe {
                Recipe::Product(out, a, b) => {
                    let a = eval(a, words);
                    let b = eval(b, words);
                    set(words, *out, a & b);
                    if let Some(operands) = operands.as_deref_mut() {
                        set(&mut operands[0], *out, a);
                        set(&mut operands[1], *out, b);
                    }
                }
                Recipe::Linear(out, a) => {
                    let v = eval(a, words);
                    set(words, *out, v);
                }
                Recipe::Difference { out, a, b, strict } => {
                    let delta = b
                        .read(words)
                        .wrapping_sub(a.read(words))
                        .wrapping_sub(*strict as u64);
                    out.write(words, delta);
                }
                Recipe::Increment { out, input } => {
                    let v = input.read(words).wrapping_add(1);
                    out.write(words, v);
                }
            }
        }
    }
    #[cfg(feature = "flock")]
    pub(crate) fn finish_operands(&self, words: &[u64], operands: &mut [Vec<u64>; 2]) {
        for (i, &mask) in self.passthrough.iter().enumerate() {
            operands[0][i] |= words[i] & mask;
            operands[1][i] |= mask;
        }
        for emission in &self.emissions {
            match emission {
                CheckEmission::Linear(row, expression) => {
                    let tmp = (words[*row as usize / 64] >> (*row % 64)) & 1;
                    let value = eval(expression, words);
                    set(&mut operands[0], *row, value ^ tmp);
                    set(&mut operands[1], *row, 1);
                }
                CheckEmission::Fixed(row, value) => {
                    set(&mut operands[0], *row, u64::from(*value));
                    set(&mut operands[1], *row, u64::from(*value));
                }
            }
        }
    }
}

pub struct CompiledComponent {
    pub component: Component,
    pub witness: WitnessPlan,
}

pub struct ComponentBuilder {
    bits: u32,
    inputs: usize,
    checks: Vec<(AffineBit, AffineBit, AffineBit)>,
    recipes: Vec<Recipe>,
    left: Vec<Vec<WordSource>>,
    right: Vec<Vec<WordSource>>,
}
impl ComponentBuilder {
    pub fn new(id: u32, input_words: usize) -> Self {
        let arguments = (0..input_words).map(|i| WordSource::Witness(i as u32));
        let input = [WordSource::Constant(0), WordSource::Constant(id as u64)]
            .into_iter()
            .chain(arguments)
            .collect();
        Self {
            bits: input_words as u32 * 64,
            inputs: input_words,
            checks: Vec::new(),
            recipes: Vec::new(),
            left: Vec::new(),
            right: vec![input],
        }
    }
    pub fn allocate_bits(&mut self, len: u32) -> Bits {
        let start = self.bits;
        self.bits += len;
        Bits { start, len }
    }
    pub fn allocate_word(&mut self) -> Word {
        while !self.bits.is_multiple_of(64) {
            let bit = self.allocate_bits(1);
            self.assert_zero(bit.bit(0));
        }
        Word(self.allocate_bits(64).start / 64)
    }
    pub fn assert_zero(&mut self, expression: AffineBit) {
        self.checks.push((
            AffineBit::constant(false),
            AffineBit::constant(false),
            expression,
        ));
    }
    pub fn product(&mut self, a: AffineBit, b: AffineBit) -> AffineBit {
        let out = self.allocate_bits(1).start;
        self.checks
            .push((a.clone(), b.clone(), AffineBit::wire(out)));
        self.recipes.push(Recipe::Product(out, a, b));
        AffineBit::wire(out)
    }
    pub fn packed_word(&mut self, bits: impl IntoIterator<Item = AffineBit>) -> Word {
        let bits = bits.into_iter().collect::<Vec<_>>();
        assert!(bits.len() <= 64);
        let word = self.allocate_word();
        for i in 0..64 {
            let value = bits.get(i).cloned().unwrap_or_default();
            self.recipes
                .push(Recipe::Linear(word.0 * 64 + i as u32, value.clone()));
            self.assert_zero(AffineBit::wire(word.0 * 64 + i as u32).xor(value));
        }
        word
    }
    pub fn call(&mut self, target: u32, arguments: &[Word]) {
        self.call_sources(
            WordSource::Constant(target as u64),
            &arguments.iter().map(|w| w.source()).collect::<Vec<_>>(),
        );
    }
    pub fn dynamic_call(&mut self, target: Word, arguments: &[Word]) {
        self.call_sources(
            target.source(),
            &arguments.iter().map(|w| w.source()).collect::<Vec<_>>(),
        );
    }
    /// Call arguments may also be public constants, without allocating witness words.
    pub fn call_sources(&mut self, target: WordSource, arguments: &[WordSource]) {
        self.left.push(
            [WordSource::Constant(0), target]
                .into_iter()
                .chain(arguments.iter().cloned())
                .collect(),
        );
    }
    pub fn read_once(&mut self, address: Word, value: &[Word]) {
        self.right.push(
            [WordSource::Constant(2), address.source()]
                .into_iter()
                .chain(value.iter().map(|w| w.source()))
                .collect(),
        );
    }
    pub fn assert_order(&mut self, previous: Bits, time: Bits, strict: bool) {
        assert_eq!((previous.len, time.len), (32, 32));
        let delta = self.allocate_bits(32);
        self.recipes.push(Recipe::Difference {
            out: delta,
            a: previous,
            b: time,
            strict,
        });
        let mut carry = AffineBit::constant(strict);
        for i in 0..32 {
            self.assert_zero(
                previous
                    .bit(i)
                    .xor(delta.bit(i))
                    .xor(carry.clone())
                    .xor(time.bit(i)),
            );
            let a = self.product(previous.bit(i), delta.bit(i));
            let b = self.product(previous.bit(i).xor(delta.bit(i)), carry);
            carry = a.xor(b);
        }
        self.assert_zero(carry);
    }
    pub fn increment(&mut self, input: Bits) -> Bits {
        assert_eq!(input.len, 32);
        let out = self.allocate_bits(32);
        self.recipes.push(Recipe::Increment { out, input });
        let mut carry = AffineBit::constant(true);
        for i in 0..32 {
            self.assert_zero(input.bit(i).xor(carry.clone()).xor(out.bit(i)));
            carry = self.product(input.bit(i), carry);
        }
        self.assert_zero(carry);
        out
    }
    /// Token arguments come after ordinary arguments. The solver fills the return token.
    pub fn call_with_token(&mut self, target: u32, arguments: &[Word], token: Bits) -> Bits {
        let returned = self.allocate_bits(32);
        self.assert_order(token, returned, false);
        let input = self.packed_word((0..32).map(|i| token.bit(i)));
        let output = self.packed_word((0..32).map(|i| returned.bit(i)));
        let args = arguments
            .iter()
            .copied()
            .chain([input, output])
            .collect::<Vec<_>>();
        self.call(target, &args);
        returned
    }
    /// A read-write access; using the same value for both sides implements a read.
    pub fn ram_access(
        &mut self,
        token: Bits,
        previous: Bits,
        address: Bits,
        read: &[Word],
        write: &[Word],
    ) -> Bits {
        assert_eq!(address.len, 32);
        assert_eq!(read.len(), write.len());
        let time = self.increment(token);
        self.assert_order(previous, time, true);
        let packed = self.packed_word(
            (0..32)
                .map(|i| address.bit(i))
                .chain((0..32).map(|i| previous.bit(i))),
        );
        self.right.push(
            [WordSource::Constant(1), packed.source()]
                .into_iter()
                .chain(read.iter().map(|w| w.source()))
                .collect(),
        );
        let packed = self.packed_word(
            (0..32)
                .map(|i| address.bit(i))
                .chain((0..32).map(|i| time.bit(i))),
        );
        self.left.push(
            [WordSource::Constant(1), packed.source()]
                .into_iter()
                .chain(write.iter().map(|w| w.source()))
                .collect(),
        );
        time
    }
    pub fn ram_read(&mut self, token: Bits, previous: Bits, address: Bits, value: &[Word]) -> Bits {
        self.ram_access(token, previous, address, value, value)
    }
    pub fn finish(mut self) -> CompiledComponent {
        if self.bits == 0 {
            let zero = self.allocate_bits(64);
            for i in 0..64 {
                self.assert_zero(zero.bit(i));
            }
        }
        while !self.bits.is_multiple_of(64) {
            let b = self.allocate_bits(1);
            self.assert_zero(b.bit(0));
        }
        if self.checks.is_empty() {
            self.assert_zero(AffineBit::constant(false));
        }
        #[cfg(feature = "flock")]
        return self.finish_flock();
        #[cfg(not(feature = "flock"))]
        {
            let input = self.bits as usize;
            let n = self.checks.len();
            let layer = Layer {
                left: self.checks.iter().map(|(a, _, _)| a.clone()).collect(),
                right: self.checks.iter().map(|(_, b, _)| b.clone()).collect(),
                add: self.checks.iter().map(|(_, _, c)| c.clone()).collect(),
            };
            CompiledComponent {
                component: Component {
                    relation: Default::default(),
                    witness_words: self.bits / 64,
                    initial: (0..input).map(|i| AffineBit::wire(i as u32)).collect(),
                    layers: vec![layer],
                    residual: (0..n).map(|i| AffineBit::wire(i as u32)).collect(),
                    left: self.left,
                    right: self.right,
                },
                witness: WitnessPlan {
                    words: input / 64,
                    input_words: self.inputs,
                    recipes: self.recipes,
                },
            }
        }
    }
    #[cfg(feature = "flock")]
    fn finish_flock(mut self) -> CompiledComponent {
        let one = self.allocate_bits(1).start;
        self.recipes
            .push(Recipe::Linear(one, AffineBit::constant(true)));
        let mut rows = vec![None; self.bits as usize];
        rows[one as usize] = Some((AffineBit::constant(true), AffineBit::constant(true)));
        let generated_linear = self
            .recipes
            .iter()
            .filter_map(|recipe| {
                if let Recipe::Linear(out, expression) = recipe {
                    let e = expression.clone().xor(AffineBit::wire(*out));
                    Some((e.constant, e.terms))
                } else {
                    None
                }
            })
            .collect::<std::collections::HashSet<_>>();
        let mut emissions = vec![CheckEmission::Fixed(one, true)];
        let checks = std::mem::take(&mut self.checks);
        let mut linear = Vec::new();
        for (a, b, c) in checks {
            if !a.constant && a.terms.is_empty() && !b.constant && b.terms.is_empty() {
                linear.push(c);
            } else {
                assert!(!c.constant && c.terms.len() == 1);
                let output = c.terms[0] as usize;
                assert!(rows[output].is_none());
                rows[output] = Some((a, b));
            }
        }
        let mut retained_identity = Vec::new();
        for expression in linear {
            if expression.terms.is_empty() && !expression.constant {
                continue;
            }
            // A single bit can use its own identity-C row, unless a product
            // constraint already occupies that output coordinate.
            if expression.terms.len() == 1 {
                let output = expression.terms[0] as usize;
                if rows[output].is_none() {
                    let value = AffineBit::constant(expression.constant);
                    emissions.push(CheckEmission::Fixed(output as u32, expression.constant));
                    rows[output] = Some((value.clone(), value));
                    continue;
                }
            }
            // A linear equality can use any unoccupied coordinate already
            // present in the expression as its identity-C output:
            // (L(w) + w_j) * 1 = w_j. Prefer later coordinates, which are
            // usually the output of a packed linear recipe. Only allocate
            // an auxiliary when all those rows have product/other checks.
            let output = if let Some(&output) = expression
                .terms
                .iter()
                .rev()
                .find(|&&i| rows[i as usize].is_none())
            {
                output
            } else {
                let output = self.allocate_bits(1).start;
                rows.push(None);
                output
            };
            if generated_linear.contains(&(expression.constant, expression.terms.clone())) {
                // Its recipe established expression = 0. Emit (w_j, 1)
                // through the whole-word masks rather than visiting each bit.
                retained_identity.push(output);
            } else {
                emissions.push(CheckEmission::Linear(output, expression.clone()));
            }
            rows[output as usize] = Some((
                expression.xor(AffineBit::wire(output)),
                AffineBit::wire(one),
            ));
        }
        let mut passthrough = vec![0u64; self.bits.div_ceil(64) as usize];
        for row in retained_identity {
            passthrough[row as usize / 64] |= 1 << (row % 64);
        }
        // Every unused witness coordinate has a tautological identity-C row.
        for (index, row) in rows.iter_mut().enumerate() {
            if row.is_none() {
                passthrough[index / 64] |= 1 << (index % 64);
                *row = Some((AffineBit::wire(index as u32), AffineBit::wire(one)));
            }
        }
        while !self.bits.is_multiple_of(64) {
            self.allocate_bits(1);
            rows.push(Some((AffineBit::default(), AffineBit::default())));
        }
        let bits = self.bits as usize;
        let (left, right) = rows.into_iter().map(Option::unwrap).unzip();
        CompiledComponent {
            component: Component {
                relation: Default::default(),
                witness_words: self.bits / 64,
                initial: (0..bits).map(|i| AffineBit::wire(i as u32)).collect(),
                layers: vec![Layer {
                    left,
                    right,
                    add: (0..bits).map(|i| AffineBit::wire(i as u32)).collect(),
                }],
                residual: (0..bits).map(|i| AffineBit::wire(i as u32)).collect(),
                left: self.left,
                right: self.right,
            },
            witness: WitnessPlan {
                words: bits / 64,
                input_words: self.inputs,
                recipes: self.recipes,
                passthrough,
                emissions,
            },
        }
    }
}
