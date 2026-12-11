//! Native field rows with affine operands. Each limb is a sparse linear form
//! over packed base words. Base-field products require a single output column.
use super::{Builder, Instruction, Word};
use crate::{E, dsl::field::Expr, description::FieldAffine};
use std::ops::Range;

#[derive(Clone)]
pub(super) enum Op {
    Copy,
    Product(FieldAffine),
    Inverse,
}
#[derive(Clone)]
pub(super) struct Apply {
    pub out: Range<usize>,
    pub a: FieldAffine,
    pub op: Op,
}

impl Builder {
    fn native_form(&self, a: &Expr) -> Expr {
        let [lo, hi] = a.0.constant;
        a.0.terms
            .iter()
            .fold(Expr::lit(E::new(lo, hi)), |s, &(i, [x, y])| {
                s.add(
                    &self
                        .checks
                        .native_word(Word::slot(i as usize))
                        .scale(E::new(x, y)),
                )
            })
    }
    pub(crate) fn field_zero(&mut self, a: Expr) {
        let form = self.native_form(&a);
        if form.0 != FieldAffine::default() {
            self.checks
                .fields
                .push([FieldAffine::default(), FieldAffine::default(), form.0]);
        }
    }
    pub(crate) fn assert_field_product(&mut self, a: Expr, b: Expr, result: Expr) {
        let row = [a, b, result].map(|v| self.native_form(&v).0);
        self.checks.fields.push(row);
    }
    fn apply(&mut self, a: Expr, op: Op, n: usize) -> (Vec<Word>, Expr) {
        let dest = self.reserve(n);
        let words: Vec<_> = dest.clone().map(Word::slot).collect();
        let out = if n == 1 {
            self.checks.native_word(words[0])
        } else {
            self.checks.native_pair([words[0], words[1]])
        };
        let left = self.native_form(&a);
        self.checks.fields.push(match &op {
            Op::Copy => [
                FieldAffine::default(),
                FieldAffine::default(),
                left.add(&out).0,
            ],
            Op::Product(b) => [left.0, self.native_form(&Expr(b.clone())).0, out.0.clone()],
            Op::Inverse => [left.0, out.0.clone(), Expr::lit(E::new(1, 0)).0],
        });
        self.code.push(Instruction::Field(Apply {
            out: dest,
            a: a.0,
            op,
        }));
        (words, out)
    }
    pub(crate) fn field_limb(&mut self, a: &Expr, j: usize) -> Word {
        let parts = &a.0.terms;
        if parts
            .iter()
            .all(|&(i, c)| c[j] <= 1 || self.width(Word::slot(i as usize)) <= 1)
        {
            let mut out = Word::constant(a.0.constant[j]);
            for &(i, c) in parts {
                let v = Word::slot(i as usize);
                let term = match c[j] {
                    0 => continue,
                    1 => v,
                    k => self.mask(v.bit(0), Word::constant(k)),
                };
                out = self.xor(out, term);
            }
            return out;
        }
        let terms = parts
            .iter()
            .filter(|(_, c)| c[j] != 0)
            .map(|&(i, c)| (i, [c[j], 0]))
            .collect();
        self.linear_base(Expr(FieldAffine {
            constant: [a.0.constant[j], 0],
            terms,
        }))
    }
    pub(crate) fn linear_base(&mut self, a: Expr) -> Word {
        self.apply(a, Op::Copy, 1).0[0]
    }
    pub(crate) fn field_product(&mut self, a: Expr, b: Expr) -> Expr {
        let n = if is_base(&a) && is_base(&b) { 1 } else { 2 };
        self.apply(a, Op::Product(b.0), n).1
    }
    pub(crate) fn require_nonzero(&mut self, a: Expr) {
        let n = if is_base(&a) { 1 } else { 2 };
        self.apply(a, Op::Inverse, n);
    }
}
pub(crate) fn is_base(a: &Expr) -> bool {
    a.0.constant[1] == 0 && a.0.terms.iter().all(|(_, c)| c[1] == 0)
}
