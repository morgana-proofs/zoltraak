//! Lower recursive field formulas and machine integers into the word DSL.
use super::Expr;
use crate::{
    E,
    description::{FieldAffine, Tuple, WordSource},
    dsl::{self, Word},
};
use WordSource::{Constant as C, Witness as W};

pub(super) fn word(v: &WordSource) -> Word {
    match *v {
        C(c) => Word::constant(c),
        W(i) => Word::slot(i as usize),
        _ => unreachable!("packed logical word"),
    }
}
pub(super) struct Words {
    b: dsl::Builder,
}
impl Words {
    #[track_caller]
    pub(super) fn new(n: usize) -> Self {
        Self {
            b: dsl::Builder::new(n),
        }
    }
    pub(super) fn advice(&mut self, n: usize) -> Vec<WordSource> {
        self.b
            .advice("words", &[], n)
            .into_iter()
            .map(Word::raw)
            .collect()
    }
    pub(super) fn event(
        &mut self,
        at: WordSource,
        on: WordSource,
        observe: bool,
        bits: WordSource,
    ) -> Vec<WordSource> {
        self.b
            .advice(
                "transcript",
                &[
                    word(&at),
                    word(&on),
                    Word::constant(observe as u64),
                    word(&bits),
                ],
                3,
            )
            .into_iter()
            .map(Word::raw)
            .collect()
    }
    pub(super) fn call(
        &mut self,
        id: &WordSource,
        args: &[WordSource],
        n: usize,
    ) -> Vec<WordSource> {
        self.b
            .call(word(id), &args.iter().map(word).collect::<Vec<_>>(), n)
            .into_iter()
            .map(Word::raw)
            .collect()
    }
    fn is_bit(&self, a: &Expr) -> bool {
        a.0.constant[0] <= 1
            && a.0.constant[1] == 0
            && a.0
                .terms
                .iter()
                .all(|&(i, c)| c == [1, 0] && self.b.width(Word::slot(i as usize)) <= 1)
    }
    fn limb(&mut self, a: &Expr, j: usize) -> Word {
        let parts = &a.0.terms;
        if parts
            .iter()
            .all(|&(i, c)| c[j] <= 1 || self.b.width(Word::slot(i as usize)) <= 1)
        {
            let mut out = Word::constant(a.0.constant[j]);
            for &(i, c) in parts {
                let v = Word::slot(i as usize);
                let term = match c[j] {
                    0 => continue,
                    1 => v,
                    k => self.b.mask(v.bit(0), Word::constant(k)),
                };
                out = self.b.xor(out, term);
            }
            return out;
        }
        let terms = parts
            .iter()
            .filter(|(_, c)| c[j] != 0)
            .map(|&(i, c)| (i, [c[j], 0]))
            .collect();
        self.b.linear_base(Expr(FieldAffine {
            constant: [a.0.constant[j], 0],
            terms,
        }))
    }
    pub(super) fn base(&mut self, a: Expr) -> WordSource {
        if !dsl::affine::is_base(&a) {
            let hi = self.limb(&a, 1);
            self.b.field_zero(Expr::word(&hi.raw()));
        }
        self.limb(&a, 0).raw()
    }
    pub(super) fn field(&mut self, a: Expr) -> Vec<WordSource> {
        (0..2).map(|j| self.limb(&a, j).raw()).collect()
    }
    pub(super) fn zero(&mut self, a: Expr) {
        if self.is_bit(&a) {
            let bit = self.limb(&a, 0);
            self.b.assert_bit_eq(bit.bit(0), Word::constant(0).bit(0));
        } else {
            self.b.field_zero(a);
        }
    }
    pub(super) fn mul(&mut self, a: Expr, b: Expr) -> Expr {
        for (x, y) in [(&a, &b), (&b, &a)] {
            if x.0.terms.is_empty() {
                let [lo, hi] = x.0.constant;
                return y.clone().scale(E::new(lo, hi));
            }
        }
        if self.is_bit(&a) && self.is_bit(&b) {
            let a = self.limb(&a, 0);
            let b = self.limb(&b, 0);
            let v = self.b.and_bits(a.bit(0), b.bit(0));
            return Expr::word(&self.b.pack_bits(&[v]).raw());
        }
        self.b.field_product(a, b)
    }
    pub(super) fn nonzero(&mut self, a: Expr) {
        self.b.require_nonzero(a);
    }
    pub(super) fn assert_product(&mut self, a: Expr, b: Expr, result: Expr) {
        self.b.assert_field_product(a, b, result);
    }
    pub(super) fn bits(&mut self, v: &WordSource, n: usize) -> Vec<Expr> {
        let w = word(v);
        self.b.assert_unsigned(w, n.try_into().unwrap());
        (0..n)
            .map(|i| Expr::word(&self.b.slice(w, i as u8, 1).raw()))
            .collect()
    }
    fn flags(&mut self, w: Word, n: usize) -> Vec<Word> {
        if let C(v) = w.raw() {
            return (0..1usize << n)
                .map(|i| Word::constant(u64::from(i as u64 == v)))
                .collect();
        }
        if n <= 6 {
            let f = self.b.one_hot(w, n as u8);
            return (0..1usize << n)
                .map(|i| self.b.slice(f, i as u8, 1))
                .collect();
        }
        let lo = self.b.slice(w, 0, 6);
        let hi = self.b.slice(w, 6, (n - 6) as u8);
        let low = self.flags(lo, 6);
        let high = self.flags(hi, n - 6);
        let mut v = Vec::with_capacity(1 << n);
        for h in high {
            for l in &low {
                let bit = self.b.and_bits(h.bit(0), l.bit(0));
                v.push(self.b.pack_bits(&[bit]));
            }
        }
        v
    }
    pub(super) fn table(&mut self, v: &WordSource, n: usize) -> Vec<Expr> {
        let w = word(v);
        self.b.assert_unsigned(w, n.try_into().unwrap());
        self.flags(w, n)
            .iter()
            .map(|f| Expr::word(&f.raw()))
            .collect()
    }
    pub(super) fn check_sum(&mut self, a: &WordSource, b: &WordSource, s: &WordSource) {
        self.b.assert_add32(word(a), word(b), word(s));
    }
    pub(super) fn increment(&mut self, a: &WordSource) -> WordSource {
        self.b.add32(word(a), Word::constant(1)).raw()
    }
    pub(super) fn finish(
        mut self,
        left: Vec<Tuple>,
        right: Vec<Tuple>,
        callable: bool,
        out: &[WordSource],
    ) -> dsl::Definition {
        let ports = |v: Vec<Tuple>| v.iter().map(|t| t.iter().map(word).collect()).collect();
        self.b.ports(ports(left), ports(right));
        let out = out.iter().map(word).collect::<Vec<_>>();
        if callable {
            self.b.finish(&out)
        } else {
            self.b.finish_permutation(&out)
        }
    }
}
