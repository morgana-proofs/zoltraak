//! Field and word operations shared by the recursive protocol definitions.
mod assembly;
use crate::dsl::typed::PackedWords;
mod reference;
pub(super) use crate::compiler::field::Expr;
use crate::{
    E,
    description::{Tuple, WordSource},
    transcript::ONE,
};
use WordSource::{Constant as C, Witness as W};
#[cfg(feature = "prover")]
pub(super) use assembly::{Kernel, run_compiled};
#[cfg(feature = "prover")]
pub use assembly::{RecursiveHost, RecursiveKernel};
pub(super) use assembly::{Assembly, Backend, Definition, Linked, linked_kernel};
#[cfg(feature = "prover")]
pub(super) use reference::Request;
pub(super) fn wires(start: usize, n: usize) -> Vec<WordSource> {
    (start..start + n).map(|i| W(i as u32)).collect()
}
pub(super) fn port(tag: u64, parts: &[&[WordSource]]) -> Vec<WordSource> {
    std::iter::once(C(tag))
        .chain(parts.iter().flat_map(|p| p.iter().cloned()))
        .collect()
}
pub(super) fn sum(x: &[Expr]) -> Expr {
    x.iter().fold(Expr::default(), |a, x| a.add(x))
}
pub(super) fn encode(x: &[Expr], f: impl Fn(usize) -> u64) -> Expr {
    x.iter().enumerate().fold(Expr::default(), |acc, (i, v)| {
        acc.add(&v.clone().scale(E::new(f(i), 0)))
    })
}
pub(super) fn table(b: &mut Builder, x: &WordSource, n: usize) -> Vec<Expr> {
    if let Engine::Packed(d) = &mut b.inner {
        return d.table(x, n);
    }
    let bits = b.bits(x, n);
    b.eq_table(&bits)
}
pub(super) fn packed(b: &mut Builder, v: &[Expr]) -> Vec<WordSource> {
    v.iter().cloned().flat_map(|e| b.field(e)).collect()
}
pub(super) fn fields(words: &[WordSource]) -> Vec<Expr> {
    let (pairs, tail) = words.as_chunks::<2>();
    assert!(tail.is_empty());
    pairs.iter().map(|v| Expr::pair(v)).collect()
}

enum Engine {
    Reference(reference::Builder),
    Packed(PackedWords),
}
pub(super) struct Builder {
    inner: Engine,
    args: usize,
    results: usize,
    pub left: Vec<Tuple>,
    pub right: Vec<Tuple>,
}
impl Builder {
    #[track_caller]
    pub fn new(mode: Backend, args: usize, results: usize) -> Self {
        let inner = match mode {
            Backend::Reference => Engine::Reference(reference::Builder::new(args, results)),
            Backend::Dsl => Engine::Packed(PackedWords::new(args)),
        };
        Self {
            inner,
            args,
            results,
            left: vec![],
            right: vec![],
        }
    }
    pub fn advice(&mut self, n: usize) -> Vec<WordSource> {
        match &mut self.inner {
            Engine::Reference(b) => b.advice(n),
            Engine::Packed(b) => b.advice(n),
        }
    }
    pub fn event(
        &mut self,
        current: WordSource,
        enabled: WordSource,
        observe: bool,
        bits: WordSource,
    ) -> Vec<WordSource> {
        match &mut self.inner {
            Engine::Reference(b) => b.event(current, enabled, observe, bits),
            Engine::Packed(b) => b.event(current, enabled, observe, bits),
        }
    }
    pub fn zero(&mut self, a: Expr) {
        match &mut self.inner {
            Engine::Reference(b) => b.zero(a),
            Engine::Packed(b) => b.zero(a),
        }
    }
    pub fn same(&mut self, a: &[WordSource], b: &[WordSource]) {
        assert_eq!(a.len(), b.len());
        for (a, b) in a.iter().zip(b) {
            self.zero(Expr::word(a).add(&Expr::word(b)));
        }
    }
    pub fn mul(&mut self, a: Expr, c: Expr) -> Expr {
        match &mut self.inner {
            Engine::Reference(b) => b.mul(a, c),
            Engine::Packed(b) => b.mul(a, c),
        }
    }
    pub fn assert_product(&mut self, a: Expr, c: Expr, result: Expr) {
        match &mut self.inner {
            Engine::Reference(b) => b.assert_product(a, c, result),
            Engine::Packed(b) => b.assert_product(a, c, result),
        }
    }
    pub fn field(&mut self, a: Expr) -> Vec<WordSource> {
        match &mut self.inner {
            Engine::Reference(b) => b.field(a),
            Engine::Packed(b) => b.field(a),
        }
    }
    pub fn base(&mut self, a: Expr) -> WordSource {
        match &mut self.inner {
            Engine::Reference(b) => b.base(a),
            Engine::Packed(b) => b.base(a),
        }
    }
    pub fn nonzero(&mut self, a: Expr) {
        match &mut self.inner {
            Engine::Reference(b) => b.nonzero(a),
            Engine::Packed(b) => b.nonzero(a),
        }
    }
    pub fn bits(&mut self, w: &WordSource, n: usize) -> Vec<Expr> {
        match &mut self.inner {
            Engine::Reference(b) => b.bits(w, n),
            Engine::Packed(b) => b.bits(w, n),
        }
    }
    pub fn check_sum(&mut self, a: &WordSource, c: &WordSource, v: &WordSource) {
        match &mut self.inner {
            Engine::Reference(b) => b.check_sum(a, c, v),
            Engine::Packed(b) => b.check_sum(a, c, v),
        }
    }
    pub fn increment(&mut self, w: &WordSource) -> WordSource {
        match &mut self.inner {
            Engine::Reference(b) => b.increment(w),
            Engine::Packed(b) => b.increment(w),
        }
    }
    pub fn call(&mut self, id: WordSource, args: Vec<WordSource>, n: usize) -> Vec<WordSource> {
        let out = match &mut self.inner {
            Engine::Reference(b) => b.call(id.clone(), args.clone(), n),
            Engine::Packed(b) => b.call(&id, &args, n),
        };
        self.left.push([vec![C(0), id], args, out.clone()].concat());
        out
    }
    pub fn finish(self, id: Option<usize>, outputs: Vec<WordSource>) -> Definition {
        assert_eq!(self.results, outputs.len());
        match self.inner {
            Engine::Reference(mut b) => {
                b.left = self.left;
                b.right = self.right;
                let (component, kernel) = b.finish(id, outputs);
                Definition::Reference(component, kernel)
            }
            Engine::Packed(b) => {
                let def = b.finish(self.left, self.right, id.is_some(), &outputs);
                Definition::word(id, self.args, self.results, def)
            }
        }
    }
    pub fn permute(&mut self, input: Vec<WordSource>) -> Vec<WordSource> {
        assert_eq!(input.len(), 25);
        self.call(C(super::partition::PERM as u64), input, 25)
    }
    pub fn hash(&mut self, msg: &[WordSource]) -> Vec<WordSource> {
        // Keccak-256 on whole little-endian words. pad10*1 always uses a block.
        let mut state = vec![C(0); 25];
        let mut it = msg.chunks_exact(17);
        for block in &mut it {
            self.absorb(&mut state, block);
        }
        let tail = it.remainder();
        let mut block = vec![C(0); 17];
        block[..tail.len()].clone_from_slice(tail);
        block[tail.len()] = C(1);
        block[16] = C(if tail.len() == 16 { 1 } else { 0 } | 1 << 63);
        self.absorb(&mut state, &block);
        state[..4].to_vec()
    }
    fn absorb(&mut self, state: &mut Vec<WordSource>, block: &[WordSource]) {
        for (a, b) in state.iter_mut().zip(block) {
            *a = self.base(Expr::word(a).add(&Expr::word(b)));
        }
        *state = self.permute(std::mem::take(state));
    }
    pub fn product(&mut self, values: impl IntoIterator<Item = Expr>) -> Expr {
        values
            .into_iter()
            .fold(Expr::lit(ONE), |a, b| self.mul(a, b))
    }
    pub fn eq(&mut self, p: &[Expr], q: &[Expr]) -> Expr {
        assert_eq!(p.len(), q.len());
        self.product(p.iter().zip(q).map(|(a, b)| a.clone().plus_one().add(b)))
    }
    pub fn eq_table(&mut self, p: &[Expr]) -> Vec<Expr> {
        let mut t = vec![Expr::lit(ONE)];
        for x in p {
            let n = t.len();
            for i in 0..n {
                let hi = self.mul(t[i].clone(), x.clone());
                t.push(hi.clone());
                let lo = t[i].clone().add(&hi);
                t[i] = Expr::pair(&self.field(lo));
            }
        }
        t
    }
    pub fn dot(&mut self, a: &[Expr], b: &[Expr]) -> Expr {
        assert_eq!(a.len(), b.len());
        a.iter().zip(b).fold(Expr::default(), |v, (a, b)| {
            v.add(&self.mul(a.clone(), b.clone()))
        })
    }
}
