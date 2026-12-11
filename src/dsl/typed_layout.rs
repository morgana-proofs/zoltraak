//! Connects the recursive protocol's shared logical layout to a typed component.
//! Logical offsets are translated at the boundary. Branded cells stay inside
//! this adapter, and the reference backend can use the same formulas and ports.

use super::{Cell, ComponentBuilder, FieldExpr, Scope, Word, raw_words};
use crate::{
    E,
    compiler::field::Expr,
    description::{Tuple, WordSource},
    dsl,
};
use WordSource::{Constant as C, Witness as W};

pub(crate) struct PackedWords {
    scope: Scope<'static>,
}

impl PackedWords {
    #[track_caller]
    pub(crate) fn new(inputs: usize) -> Self {
        let mut scope = Scope::new(inputs);
        // The recursive layout already declares the inputs in logical order.
        scope.next_input = inputs;
        Self { scope }
    }

    fn word(&self, source: &WordSource) -> Word<'static> {
        match *source {
            C(value) => Word::constant(value),
            W(index) => {
                self.check_index(index);
                Cell::new(dsl::Word::slot(index as usize))
            }
            _ => unreachable!("recursive layout expects a logical word"),
        }
    }

    fn check_index(&self, index: u32) {
        assert!(
            (index as usize) < self.scope.builder.checks.bindings.len(),
            "recursive logical word outside this component"
        );
    }

    fn expression(&self, value: Expr) -> FieldExpr<'static> {
        for &(index, _) in &value.0.terms {
            self.check_index(index);
        }
        Cell::new(value)
    }

    fn words(&self, sources: &[WordSource]) -> Vec<Word<'static>> {
        sources.iter().map(|source| self.word(source)).collect()
    }

    pub(crate) fn advice(&mut self, count: usize) -> Vec<WordSource> {
        self.scope.advice_word_vec("words", &[], count).into_iter().map(raw).collect()
    }

    pub(crate) fn event(
        &mut self,
        at: WordSource,
        on: WordSource,
        observe: bool,
        bits: WordSource,
    ) -> Vec<WordSource> {
        let inputs = [self.word(&at), self.word(&on), Word::constant(u64::from(observe)), self.word(&bits)];
        self.scope.advice_words::<3>("transcript", &inputs).into_iter().map(raw).collect()
    }

    pub(crate) fn call(&mut self, id: &WordSource, args: &[WordSource], count: usize) -> Vec<WordSource> {
        let target = self.word(id);
        let args = self.words(args);
        self.scope.call_words(target, &args, count).into_iter().map(raw).collect()
    }

    fn is_bit(&self, value: &FieldExpr<'static>) -> bool {
        let Cell(Expr(affine), _) = value;
        affine.constant[0] <= 1
            && affine.constant[1] == 0
            && affine.terms.iter().all(|&(i, c)| {
                c == [1, 0] && self.scope.builder.width(dsl::Word::slot(i as usize)) <= 1
            })
    }

    pub(crate) fn base(&mut self, value: Expr) -> WordSource {
        let expr = self.expression(value);
        if !dsl::affine::is_base(&expr.0) {
            let high = self.scope.field_limb(&expr, 1);
            let high = self.scope.affine_field(E::new(0, 0), &[(&high, E::new(1, 0))]);
            self.scope.assert_field_expr_zero(high);
        }
        raw(self.scope.field_limb(&expr, 0))
    }

    pub(crate) fn field(&mut self, value: Expr) -> Vec<WordSource> {
        let value = self.expression(value);
        self.scope.field_expr_to_words(&value).into_iter().map(raw).collect()
    }

    pub(crate) fn zero(&mut self, value: Expr) {
        let value = self.expression(value);
        if self.is_bit(&value) {
            let word = self.scope.field_limb(&value, 0);
            self.scope.assert_bits_equal(&[word.bit(0)], &[Word::constant(0).bit(0)]);
        } else {
            self.scope.assert_field_expr_zero(value);
        }
    }

    pub(crate) fn mul(&mut self, left: Expr, right: Expr) -> Expr {
        let left = self.expression(left);
        let right = self.expression(right);
        for (x, y) in [(&left, &right), (&right, &left)] {
            let Cell(Expr(affine), _) = x;
            if affine.terms.is_empty() {
                let [lo, hi] = affine.constant;
                return self.scope.scale_field_expr(y.clone(), E::new(lo, hi)).0;
            }
        }
        if self.is_bit(&left) && self.is_bit(&right) {
            let a = self.scope.field_limb(&left, 0);
            let b = self.scope.field_limb(&right, 0);
            let [value] = self.scope.and_bits([&a.bit(0)], [&b.bit(0)]);
            return Expr::word(&raw(self.scope.pack_bits(&[&value])));
        }
        self.scope.mul_field_expr(left, right).0
    }

    pub(crate) fn nonzero(&mut self, value: Expr) {
        let value = self.expression(value);
        self.scope.assert_field_expr_nonzero(value);
    }

    pub(crate) fn assert_product(&mut self, a: Expr, b: Expr, result: Expr) {
        let [a, b, result] = [a, b, result].map(|value| self.expression(value));
        self.scope.assert_field_product(a, b, result);
    }

    pub(crate) fn bits(&mut self, value: &WordSource, count: usize) -> Vec<Expr> {
        let value = self.word(value);
        self.scope.assert_words_unsigned([&value], count.try_into().unwrap());
        (0..count).map(|i| {
            let [bit] = self.scope.slice_words([&value], i as u8, 1);
            Expr::word(&raw(bit))
        }).collect()
    }

    fn flags(&mut self, word: Word<'static>, count: usize) -> Vec<Word<'static>> {
        if let C(value) = raw(word) {
            return (0..1usize << count)
                .map(|i| Word::constant(u64::from(i as u64 == value)))
                .collect();
        }
        if count <= 6 {
            let [selector] = self.scope.decode_words([&word], count as u8);
            let [flags] = self.scope.selector_words([&selector]);
            return (0..1usize << count)
                .map(|i| self.scope.slice_words([&flags], i as u8, 1)[0])
                .collect();
        }
        let [lo] = self.scope.slice_words([&word], 0, 6);
        let [hi] = self.scope.slice_words([&word], 6, (count - 6) as u8);
        let low = self.flags(lo, 6);
        let high = self.flags(hi, count - 6);
        let mut output = Vec::with_capacity(1 << count);
        for h in high {
            for l in &low {
                let [bit] = self.scope.and_bits([&h.bit(0)], [&l.bit(0)]);
                output.push(self.scope.pack_bits(&[&bit]));
            }
        }
        output
    }

    pub(crate) fn table(&mut self, value: &WordSource, count: usize) -> Vec<Expr> {
        let value = self.word(value);
        self.scope.assert_words_unsigned([&value], count.try_into().unwrap());
        self.flags(value, count).into_iter().map(|flag| Expr::word(&raw(flag))).collect()
    }

    pub(crate) fn check_sum(&mut self, a: &WordSource, b: &WordSource, sum: &WordSource) {
        let [a, b, sum] = [a, b, sum].map(|word| self.word(word));
        self.scope.assert_word_sums([&a], [&b], [&sum], 32);
    }

    pub(crate) fn increment(&mut self, value: &WordSource) -> WordSource {
        let value = self.word(value);
        raw(self.scope.add_words32([&value], [&Word::constant(1)])[0])
    }

    pub(crate) fn finish(
        mut self,
        left: Vec<Tuple>,
        right: Vec<Tuple>,
        callable: bool,
        out: &[WordSource],
    ) -> dsl::Definition {
        // The shared layout interleaves call and explicit ports. Retain its
        // order instead of the order in which the typed call operations ran.
        let ports = |tuples: Vec<Tuple>| tuples.iter().map(|tuple| raw_words(&self.words(tuple))).collect();
        self.scope.builder.ports(ports(left), ports(right));
        let out = self.words(out);
        if callable {
            self.scope.receive(&out);
        } else {
            self.scope.return_words(&out);
        }
        self.scope.finish().expect("valid recursive component layout")
    }
}

fn raw(word: Word<'_>) -> WordSource {
    word.0.raw()
}
