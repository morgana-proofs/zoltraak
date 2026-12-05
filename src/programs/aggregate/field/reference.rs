//! Straight-line native-field RCS components and the witness recipes for the
//! same rows. Callee results are authenticated by ordinary RCS call tuples.
use crate::E;
pub(super) use crate::compiler::field::Expr;
#[cfg(feature = "prover")]
use crate::compiler::field::limbs;
use crate::description::{Component, FieldAffine, FieldRow, Relation, Tuple, WordSource};
use crate::transcript::ONE;
#[cfg(feature = "prover")]
use crate::transcript::ZERO;
use WordSource::{Constant as C, Witness as W};

use super::wires;
#[cfg_attr(not(feature = "prover"), allow(dead_code))]
enum Step {
    Advice(usize, usize),
    Event {
        first: usize,
        current: WordSource,
        enabled: WordSource,
        observe: bool,
        bits: WordSource,
    },
    Product(usize, Expr, Expr),
    Copy(usize, Expr, usize),
    Bits(usize, WordSource, usize),
    Inverse(usize, Expr),
    Call(usize, WordSource, Vec<WordSource>, usize),
}
#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(in crate::programs::aggregate) struct Kernel {
    #[cfg(feature = "prover")]
    receipts: Vec<Tuple>,
    args: usize,
    outputs: Vec<WordSource>,
    nwords: usize,
    steps: Vec<Step>,
}
pub(super) struct Builder {
    args: usize,
    results: usize,
    next: usize,
    steps: Vec<Step>,
    rows: Vec<FieldRow>,
    pub left: Vec<Tuple>,
    pub right: Vec<Tuple>,
}
impl Builder {
    pub fn new(args: usize, results: usize) -> Self {
        Self {
            args,
            results,
            next: args + results,
            steps: vec![],
            rows: vec![],
            left: vec![],
            right: vec![],
        }
    }
    fn alloc(&mut self, n: usize) -> usize {
        let i = self.next;
        self.next += n;
        i
    }
    pub fn event(
        &mut self,
        current: WordSource,
        enabled: WordSource,
        observe: bool,
        bits: WordSource,
    ) -> Vec<WordSource> {
        let first = self.alloc(3);
        self.steps.push(Step::Event {
            first,
            current,
            enabled,
            observe,
            bits,
        });
        wires(first, 3)
    }
    pub fn advice(&mut self, n: usize) -> Vec<WordSource> {
        let i = self.alloc(n);
        self.steps.push(Step::Advice(i, n));
        wires(i, n)
    }
    pub fn zero(&mut self, expr: Expr) {
        self.rows
            .push([FieldAffine::default(), FieldAffine::default(), expr.0]);
    }
    pub fn assert_product(&mut self, a: Expr, b: Expr, result: Expr) {
        self.rows.push([a.0, b.0, result.0]);
    }
    pub fn same(&mut self, a: &[WordSource], b: &[WordSource]) {
        assert_eq!(a.len(), b.len());
        for (x, y) in a.iter().zip(b) {
            self.zero(Expr::word(x).add(&Expr::word(y)));
        }
    }
    pub fn mul(&mut self, a: Expr, b: Expr) -> Expr {
        if a.0.terms.is_empty() {
            let [c, d] = a.0.constant;
            return b.scale(E::new(c, d));
        }
        if b.0.terms.is_empty() {
            let [c, d] = b.0.constant;
            return a.scale(E::new(c, d));
        }
        let i = self.alloc(2);
        self.steps.push(Step::Product(i, a.clone(), b.clone()));
        let out = Expr::pair(&wires(i, 2));
        self.rows.push([a.0, b.0, out.0.clone()]);
        out
    }
    pub fn field(&mut self, a: Expr) -> Vec<WordSource> {
        self.copy(a, 2)
    }
    pub fn base(&mut self, a: Expr) -> WordSource {
        self.copy(a, 1).pop().unwrap()
    }
    fn copy(&mut self, a: Expr, n: usize) -> Vec<WordSource> {
        if a.0.terms.is_empty() {
            assert!(n == 2 || a.0.constant[1] == 0);
            return a.0.constant[..n].iter().copied().map(C).collect();
        }
        if a.0.constant == [0, 0] {
            match a.0.terms.as_slice() {
                &[(i, [1, 0])] if n == 1 => return vec![W(i)],
                &[(i, [1, 0]), (j, [0, 1])] if n == 2 => return vec![W(i), W(j)],
                _ => {}
            }
        }
        let i = self.alloc(n);
        let v = wires(i, n);
        let out = if n == 1 {
            Expr::word(&v[0])
        } else {
            Expr::pair(&v)
        };
        self.steps.push(Step::Copy(i, a.clone(), n));
        self.zero(a.add(&out));
        v
    }
    pub fn nonzero(&mut self, x: Expr) {
        let i = self.alloc(2);
        self.steps.push(Step::Inverse(i, x.clone()));
        self.rows
            .push([x.0, Expr::pair(&wires(i, 2)).0, Expr::lit(ONE).0]);
    }
    pub fn bits(&mut self, word: &WordSource, n: usize) -> Vec<Expr> {
        assert!(n <= 64);
        let i = self.alloc(n);
        self.steps.push(Step::Bits(i, word.clone(), n));
        let bits: Vec<_> = wires(i, n).iter().map(Expr::word).collect();
        let mut sum = Expr::word(word);
        for (j, b) in bits.iter().enumerate() {
            self.rows
                .push([b.0.clone(), b.clone().plus_one().0, FieldAffine::default()]);
            sum = sum.add(&b.clone().scale(E::new(1 << j, 0)));
        }
        self.zero(sum);
        bits
    }
    /// Ordinary unsigned addition. The three words are canonical 32-bit
    /// integers, and carry out of the most significant bit is forbidden.
    pub fn check_sum(&mut self, a: &WordSource, c: &WordSource, result: &WordSource) {
        let (a, c) = (self.bits(a, 32), self.bits(c, 32));
        let mut v = Expr::word(result);
        let mut carry = Expr::default();
        for (i, (x, y)) in a.into_iter().zip(c).enumerate() {
            let different = x.clone().add(&y);
            v = v.add(&different.clone().add(&carry).scale(E::new(1 << i, 0)));
            let both = self.mul(x, y);
            carry = both.add(&self.mul(carry, different));
        }
        self.zero(carry);
        self.zero(v);
    }
    pub fn increment(&mut self, v: &WordSource) -> WordSource {
        let bits = self.bits(v, 32);
        let mut out = Expr::word(v);
        let mut carry = Expr::lit(ONE);
        for (j, b) in bits.into_iter().enumerate() {
            out = out.add(&carry.clone().scale(E::new(1 << j, 0)));
            carry = self.mul(carry, b);
        }
        self.zero(carry);
        self.base(out)
    }
    pub fn call(&mut self, id: WordSource, args: Vec<WordSource>, n: usize) -> Vec<WordSource> {
        let i = self.alloc(n);
        let out = wires(i, n);
        self.steps.push(Step::Call(i, id.clone(), args.clone(), n));
        self.left.push([vec![C(0), id], args, out.clone()].concat());
        out
    }
    pub fn finish(mut self, id: Option<usize>, outputs: Vec<WordSource>) -> (Component, Kernel) {
        assert_eq!(outputs.len(), self.results);
        if let Some(id) = id {
            self.right.insert(
                0,
                [vec![C(0), C(id as u64)], wires(0, self.args + self.results)].concat(),
            );
        }
        self.same(&wires(self.args, self.results), &outputs);
        if self.rows.is_empty() {
            self.zero(Expr::default());
        }
        #[cfg(feature = "prover")]
        let receipts = self
            .left
            .iter()
            .filter(|t| matches!(t.first(),Some(C(n)) if *n>2) || matches!(t.first(), Some(W(_))))
            .cloned()
            .collect();
        (
            Component {
                witness_words: self.next as u32,
                left: self.left,
                right: self.right,
                relation: Relation::FieldR1cs { rows: self.rows },
            },
            Kernel {
                #[cfg(feature = "prover")]
                receipts,
                args: self.args,
                outputs,
                nwords: self.next,
                steps: self.steps,
            },
        )
    }
}
#[cfg(feature = "prover")]
pub(in crate::programs::aggregate) enum Request<'a> {
    Call(usize, &'a [u64]),
    Event {
        current: u64,
        observe: bool,
        bits: u32,
    },
}

#[cfg(feature = "prover")]
impl Kernel {
    pub fn ports(&self) -> &[Tuple] {
        &self.receipts
    }
    pub fn run_io(
        &self,
        args: &[u64],
        mut advice: &[u64],
        mut solve: impl FnMut(Request) -> crate::Result<Vec<u64>>,
    ) -> crate::Result<(Vec<u64>, Vec<u64>)> {
        use crate::Error;
        if args.len() != self.args {
            return Err(Error::Statement("recursive component input length"));
        }
        let mut f = vec![0; self.nwords];
        f[..args.len()].copy_from_slice(args);
        for op in &self.steps {
            match op {
                Step::Event {
                    first,
                    current,
                    enabled,
                    observe,
                    bits,
                } => {
                    let current = current.evaluate(&f);
                    let v = if enabled.evaluate(&f) == 0 {
                        vec![current, 0, 0]
                    } else {
                        solve(Request::Event {
                            current,
                            observe: *observe,
                            bits: bits.evaluate(&f) as u32,
                        })?
                    };
                    if v.len() != 3 {
                        return Err(Error::Statement("recursive transcript result"));
                    }
                    f[*first..*first + 3].copy_from_slice(&v);
                }
                &Step::Advice(i, n) => {
                    let Some((data, rest)) = advice.split_at_checked(n) else {
                        return Err(Error::Statement("recursive component advice exhausted"));
                    };
                    f[i..i + n].copy_from_slice(data);
                    advice = rest;
                }
                Step::Product(i, a, b) => {
                    let x = a.eval(&f) * b.eval(&f);
                    f[*i..*i + 2].copy_from_slice(&limbs(x));
                }
                Step::Copy(i, a, n) => {
                    let x = a.eval(&f);
                    f[*i..*i + n].copy_from_slice(&limbs(x)[..*n]);
                }
                Step::Bits(i, a, n) => {
                    let v = a.evaluate(&f);
                    for j in 0..*n {
                        f[*i + j] = v >> j & 1;
                    }
                }
                Step::Inverse(i, a) => {
                    let x = a.eval(&f);
                    if x == ZERO {
                        return Err(Error::Reduction("recursive nonzero"));
                    }
                    f[*i..*i + 2].copy_from_slice(&limbs(x.inv()));
                }
                Step::Call(i, id, args, n) => {
                    let v = solve(Request::Call(
                        id.evaluate(&f) as usize,
                        &args.iter().map(|s| s.evaluate(&f)).collect::<Vec<_>>(),
                    ))?;
                    if v.len() != *n {
                        return Err(Error::Statement("recursive callee result length"));
                    }
                    f[*i..*i + n].copy_from_slice(&v);
                }
            }
        }
        if !advice.is_empty() {
            return Err(Error::Statement("unconsumed recursive component advice"));
        }
        let out = self
            .outputs
            .iter()
            .map(|s| s.evaluate(&f))
            .collect::<Vec<_>>();
        f[self.args..self.args + out.len()].copy_from_slice(&out);
        Ok((f, out))
    }
}
