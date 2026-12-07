//! Lower one RCS component to a Flock Boolean circuit and its bus terms.
//!
//! Flock rows have the circuit shape `(A z)(B z) = z`: every witness bit is
//! either a free input or defined by exactly one row. RCS constraints are a
//! plain list of `A AND B XOR C = 0`. A first pass turns each constraint whose
//! `C` side offers an unread free bit into that bit's definition. The rest
//! become Flock assertions.
//!
//! A tuple coordinate is one committed 128-bit word: two consecutive tuple
//! words, low then high. Constants travel in the bus term. Free witness words
//! that land on a coordinate are wired there directly; anything else is copied
//! into an output word by linear rows.
use crate::description::{AffineBit, Component, Layer, Relation, WordSource};
use crate::{Error, Result};
use flock_prover::circuit::boolean::{
    BooleanCircuit, CircuitBuilder, ColumnRole, ColumnSchema, ColumnVisitor, LinearExpr, Var,
};
use std::collections::HashMap;

const NONE: u32 = u32::MAX;

/// The RCS source of each bit of a wired input word. `NONE` is an unused bit.
#[derive(Clone, Debug)]
pub(crate) enum InputWord {
    /// Two whole frame words, low then high.
    Words(u32, u32),
    Bits(Box<[u32; 128]>),
}

impl InputWord {
    pub fn read(&self, frame: &[u64]) -> (u64, u64) {
        match self {
            Self::Words(lo, hi) => (frame[*lo as usize], frame[*hi as usize]),
            Self::Bits(bits) => {
                let half = |bits: &[u32]| {
                    bits.iter().enumerate().fold(0u64, |v, (i, &b)| {
                        if b == NONE {
                            v
                        } else {
                            v | ((frame[b as usize / 64] >> (b % 64)) & 1) << i
                        }
                    })
                };
                (half(&bits[..64]), half(&bits[64..]))
            }
        }
    }
}

/// One tuple coordinate: an io word of the gate (inputs first, then outputs)
/// plus a constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Term {
    pub word: Option<usize>,
    pub constant: (u64, u64),
}

pub(crate) struct Shape {
    /// Words of one witness frame.
    pub frame_words: usize,
    pub circuit: BooleanCircuit,
    pub input_names: Vec<String>,
    pub output_names: Vec<String>,
    pub inputs: Vec<InputWord>,
    /// Sent tuples: calls and produced RAM states.
    pub left: Vec<Vec<Term>>,
    /// Received tuples: the component input, consumed RAM states, read-once cells.
    pub right: Vec<Vec<Term>>,
}

pub(crate) struct Schema(pub Vec<(String, ColumnRole, usize, usize)>);

impl ColumnSchema for Schema {
    type Cols<T> = Vec<Vec<T>>;
    fn columns<V: ColumnVisitor>(&self, v: &mut V) -> Vec<Vec<V::Value>> {
        self.0
            .iter()
            .map(|(name, role, width, align)| v.bits(name, role.clone(), *width, *align))
            .collect()
    }
}

/// An affine form with each term appearing once.
#[derive(Clone, Default)]
struct Form {
    constant: bool,
    terms: Vec<u32>,
}

impl Form {
    fn new(a: &AffineBit) -> Self {
        let mut terms = a.terms.clone();
        terms.sort_unstable();
        let mut out = Vec::with_capacity(terms.len());
        for t in terms {
            if out.last() == Some(&t) {
                out.pop();
            } else {
                out.push(t);
            }
        }
        Self {
            constant: a.constant,
            terms: out,
        }
    }
    fn xor(&self, other: &Self) -> Self {
        let (mut i, mut j) = (0, 0);
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        while i < self.terms.len() && j < other.terms.len() {
            match self.terms[i].cmp(&other.terms[j]) {
                std::cmp::Ordering::Less => {
                    terms.push(self.terms[i]);
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    terms.push(other.terms[j]);
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }
        terms.extend_from_slice(&self.terms[i..]);
        terms.extend_from_slice(&other.terms[j..]);
        Self {
            constant: self.constant ^ other.constant,
            terms,
        }
    }
    fn without(&self, bit: u32) -> Self {
        Self {
            constant: self.constant,
            terms: self.terms.iter().copied().filter(|&t| t != bit).collect(),
        }
    }
    fn is_zero(&self) -> bool {
        !self.constant && self.terms.is_empty()
    }
    fn is_one(&self) -> bool {
        self.constant && self.terms.is_empty()
    }
}

enum Row {
    /// `bit = lhs AND rhs`.
    And(u32, Form, Form),
    /// `bit = form`.
    Linear(u32, Form),
    /// `lhs AND rhs = result`, defining nothing.
    Assert(Form, Form, Form),
}

fn rows(layer: &Layer, bits: usize) -> (Vec<Row>, Vec<bool>) {
    let mut defined = vec![false; bits];
    let mut read = vec![false; bits];
    let mut out = Vec::with_capacity(layer.left.len());
    for ((a, b), c) in layer.left.iter().zip(&layer.right).zip(&layer.add) {
        let (a, b, c) = (Form::new(a), Form::new(b), Form::new(c));
        let free =
            |t: u32, read: &[bool], defined: &[bool]| !read[t as usize] && !defined[t as usize];
        let linear = if a.is_zero() || b.is_zero() {
            Some(c.clone())
        } else if a.is_one() {
            Some(b.xor(&c))
        } else if b.is_one() {
            Some(a.xor(&c))
        } else {
            None
        };
        let row = match linear {
            Some(e) => match e.terms.iter().rev().find(|&&t| free(t, &read, &defined)) {
                Some(&t) => Row::Linear(t, e.without(t)),
                None => Row::Assert(
                    e,
                    Form {
                        constant: true,
                        terms: vec![],
                    },
                    Form::default(),
                ),
            },
            None => match c.terms[..] {
                [t] if !c.constant
                    && free(t, &read, &defined)
                    && !a.terms.contains(&t)
                    && !b.terms.contains(&t) =>
                {
                    Row::And(t, a, b)
                }
                _ => Row::Assert(a, b, c),
            },
        };
        let mut mark = |f: &Form| f.terms.iter().for_each(|&t| read[t as usize] = true);
        match &row {
            Row::And(t, a, b) => {
                defined[*t as usize] = true;
                mark(a);
                mark(b);
            }
            Row::Linear(t, e) => {
                defined[*t as usize] = true;
                mark(e);
            }
            Row::Assert(a, b, c) => {
                mark(a);
                mark(b);
                mark(c);
            }
        }
        out.push(row);
    }
    (out, defined)
}

/// The 128 bit forms of one coordinate, and its constant.
fn coordinate(pair: &[WordSource]) -> (Vec<Vec<u32>>, (u64, u64)) {
    let mut forms = vec![Vec::new(); 128];
    let mut constant = [0u64; 2];
    for (half, source) in pair.iter().enumerate() {
        for bit in 0..64 {
            let form = Form::new(&source.bit(bit));
            constant[half] |= u64::from(form.constant) << bit;
            forms[64 * half + bit] = form.terms;
        }
    }
    (forms, (constant[0], constant[1]))
}

pub(crate) fn lower(component: &Component) -> Result<Shape> {
    let Relation::R1cs { constraints } = &component.relation else {
        return Err(Error::Description(
            "the Flock backend proves Boolean R1CS and Keccak components".into(),
        ));
    };
    let bits = component.witness_words as usize * 64;
    let (rows, defined) = rows(constraints, bits);

    // Coordinates, in port order. Identical ones share a word.
    let mut placed = vec![false; bits];
    let mut inputs = Vec::<InputWord>::new();
    let mut outputs = Vec::<Vec<Vec<u32>>>::new();
    #[derive(Clone, Copy)]
    enum Slot {
        Input(usize),
        Output(usize),
    }
    /// A coordinate before the input count is known.
    type Pending = (Option<Slot>, (u64, u64));
    let mut known = HashMap::<Vec<Vec<u32>>, Slot>::new();
    let mut sides = Vec::new();
    for side in [&component.left, &component.right] {
        let mut tuples = Vec::new();
        for tuple in side {
            let mut terms = Vec::new();
            for pair in tuple.chunks(2) {
                let (forms, constant) = coordinate(pair);
                if forms.iter().all(Vec::is_empty) {
                    terms.push((None, constant));
                    continue;
                }
                let slot = *known.entry(forms.clone()).or_insert_with(|| {
                    let mut seen = std::collections::HashSet::new();
                    let direct = forms.iter().all(|f| match f[..] {
                        [b] => !defined[b as usize] && !placed[b as usize] && seen.insert(b),
                        _ => false,
                    });
                    if direct {
                        let source: Vec<u32> = forms.iter().map(|f| f[0]).collect();
                        source.iter().for_each(|&b| placed[b as usize] = true);
                        let whole = |half: &[u32]| {
                            (half[0].is_multiple_of(64)
                                && half
                                    .iter()
                                    .enumerate()
                                    .all(|(i, &b)| b == half[0] + i as u32))
                            .then_some(half[0] / 64)
                        };
                        inputs.push(match (whole(&source[..64]), whole(&source[64..])) {
                            (Some(lo), Some(hi)) => InputWord::Words(lo, hi),
                            _ => InputWord::Bits(Box::new(source.try_into().unwrap())),
                        });
                        Slot::Input(inputs.len() - 1)
                    } else {
                        outputs.push(forms.clone());
                        Slot::Output(outputs.len() - 1)
                    }
                });
                terms.push((Some(slot), constant));
            }
            tuples.push(terms);
        }
        sides.push(tuples);
    }
    // Every other free bit still needs a wired input word.
    let rest: Vec<u32> = (0..bits as u32)
        .filter(|&b| !defined[b as usize] && !placed[b as usize])
        .collect();
    for chunk in rest.chunks(128) {
        let mut source = [NONE; 128];
        source[..chunk.len()].copy_from_slice(chunk);
        inputs.push(InputWord::Bits(Box::new(source)));
    }

    let n_in = inputs.len();
    let resolve = |sides: &[Vec<Vec<Pending>>], i: usize| -> Vec<Vec<Term>> {
        sides[i]
            .iter()
            .map(|tuple| {
                tuple
                    .iter()
                    .map(|&(slot, constant)| Term {
                        word: slot.map(|s| match s {
                            Slot::Input(i) => i,
                            Slot::Output(i) => n_in + i,
                        }),
                        constant,
                    })
                    .collect()
            })
            .collect()
    };
    let (left, right) = (resolve(&sides, 0), resolve(&sides, 1));

    let input_names: Vec<String> = (0..n_in).map(|i| format!("i{i}")).collect();
    let output_names: Vec<String> = (0..outputs.len()).map(|i| format!("o{i}")).collect();
    let internal: Vec<u32> = (0..bits as u32).filter(|&b| defined[b as usize]).collect();
    let mut schema = Vec::new();
    for name in &input_names {
        schema.push((name.clone(), ColumnRole::Input, 128, 128));
    }
    if !internal.is_empty() {
        schema.push(("w".to_string(), ColumnRole::Witness, internal.len(), 1));
    }
    for name in &output_names {
        schema.push((name.clone(), ColumnRole::Output, 128, 128));
    }

    let compiled = CircuitBuilder::compile(Schema(schema), |b, columns| {
        let mut vars: Vec<Option<Var>> = vec![None; bits];
        for (word, column) in inputs.iter().zip(columns) {
            match word {
                InputWord::Words(lo, hi) => {
                    for i in 0..64 {
                        vars[*lo as usize * 64 + i] = Some(column[i]);
                        vars[*hi as usize * 64 + i] = Some(column[64 + i]);
                    }
                }
                InputWord::Bits(source) => {
                    for (i, &bit) in source.iter().enumerate() {
                        if bit != NONE {
                            vars[bit as usize] = Some(column[i]);
                        }
                    }
                }
            }
        }
        if !internal.is_empty() {
            for (&bit, &var) in internal.iter().zip(&columns[n_in]) {
                vars[bit as usize] = Some(var);
            }
        }
        let expr = |b: &mut CircuitBuilder, constant: bool, terms: &[u32]| -> LinearExpr {
            let mut items: Vec<LinearExpr> = terms
                .iter()
                .map(|&t| vars[t as usize].expect("placed witness bit").into())
                .collect();
            if constant {
                items.push(b.one().into());
            }
            match items.len() {
                0 => b.zero(),
                1 => items[0],
                _ => b.xor(items),
            }
        };
        let form = |b: &mut CircuitBuilder, f: &Form| expr(b, f.constant, &f.terms);
        for row in &rows {
            match row {
                Row::And(t, lhs, rhs) => {
                    let (lhs, rhs) = (form(b, lhs), form(b, rhs));
                    b.define_and(vars[*t as usize].unwrap(), lhs, rhs);
                }
                Row::Linear(t, e) => {
                    let e = form(b, e);
                    b.define_linear(vars[*t as usize].unwrap(), e);
                }
                Row::Assert(lhs, rhs, result) => {
                    let (lhs, rhs, result) = (form(b, lhs), form(b, rhs), form(b, result));
                    b.constrain(lhs, rhs, result);
                }
            }
        }
        let first = columns.len() - outputs.len();
        for (forms, column) in outputs.iter().zip(&columns[first..]) {
            for (terms, &var) in forms.iter().zip(column) {
                let e = expr(b, false, terms);
                b.define_linear(var, e);
            }
        }
    });

    Ok(Shape {
        frame_words: component.witness_words as usize,
        circuit: compiled.circuit().clone(),
        input_names,
        output_names,
        inputs,
        left,
        right,
    })
}

/// A gate with `width` free wired words and no constraints. The verifier
/// wires each of its cells to a public word.
pub(crate) fn boundary(width: usize) -> (BooleanCircuit, Vec<String>) {
    let names: Vec<String> = (0..width).map(|i| format!("i{i}")).collect();
    let schema = names
        .iter()
        .map(|name| (name.clone(), ColumnRole::Input, 128, 128))
        .collect();
    let compiled = CircuitBuilder::compile(Schema(schema), |_, _| {});
    (compiled.circuit().clone(), names)
}
