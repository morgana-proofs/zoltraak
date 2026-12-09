//! One program-bound functional of T and the §14 reduction to a single point.
use super::{
    Verifier,
    protocol::Scalar,
    shape::{CHANNELS, Program, ensure},
};
use crate::{
    Digest, E, Result,
    error::require,
    transcript::{ONE, ZERO, eq_eval, eq_index},
};

/// Local operand weights. Tuple coordinates occupy the low word bits of a,
/// followed by the slot. A virtual final product-tree selector may exceed
/// the actual slot width and contributes its zero-padding factor here.
#[derive(Clone, Debug)]
pub(super) struct Operands<F = E> {
    pub native: Vec<F>,
    pub boolean: Vec<F>,
    pub slot: Vec<F>,
    pub gamma: Vec<F>,
    pub scales: [F; 8],
}
impl Operands {
    fn at(&self, p: &Program, op: &[E], a: &[E]) -> E {
        let w = p.words();
        let s = p.slots();
        let gamma = self
            .gamma
            .iter()
            .enumerate()
            .map(|(j, &v)| v * eq_index(&a[..w], j))
            .sum::<E>();
        let tuple = gamma
            * eq_eval(&self.slot[..s], &a[w..w + s])
            * eq_index(&self.slot[s..], 0)
            * eq_index(&a[w + s..], 0);
        let native = eq_eval(a, &self.native);
        let boolean = eq_eval(a, &self.boolean);
        CHANNELS
            .iter()
            .enumerate()
            .map(|(i, _)| {
                self.scales[i]
                    * eq_index(op, i)
                    * match i {
                        0..=2 => native,
                        3..=5 => boolean,
                        _ => tuple,
                    }
            })
            .sum::<E>()
    }
}
/// A fresh conditional obligation from a fully read tiled proof.
#[derive(Clone, Debug)]
pub struct TemplateClaim<F = E> {
    pub(super) identity: Digest,
    pub(super) operands: Operands<F>,
    pub(super) u: Vec<F>,
    pub(super) z0: Vec<F>,
    pub(super) z: Vec<F>,
    pub value: F,
}
fn triple(a: &[E], b: &[E], c: &[E]) -> E {
    a.iter().zip(b).zip(c).fold(ONE, |v, ((&x, &y), &z)| {
        v * ((ONE + x) * (ONE + y) * (ONE + z) + x * y * z)
    })
}
impl TemplateClaim {
    pub fn program_id(&self) -> Digest {
        self.identity
    }
    pub(super) fn weight(&self, p: &Program, t: &[E]) -> E {
        let (op, t) = t.split_at(3);
        let (a, t) = t.split_at(usize::from(p.output_bits));
        let (u, z) = t.split_at(1 + usize::from(p.input_bits));
        self.operands.at(p, op, a) * eq_eval(&self.u, u) * triple(&self.z0, &self.z, z)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Accumulator {
    pub program_id: Digest,
    pub point: Vec<E>,
    pub value: E,
}
// Small ordinary axes are reused across every nonzero coefficient. For wide
// sparse axes use the same chunked equality tables as the tiling evaluator.
enum Lookup<F = E> {
    Table(Vec<F>),
    Chunks(super::tiling::Suffix<F>),
}
impl<F: Scalar> Lookup<F> {
    fn new(p: &[F], chunk: usize) -> Self {
        if p.len() <= 16 {
            Self::Table(F::eq_kernel(p))
        } else {
            Self::Chunks(super::tiling::Suffix::new(p, chunk))
        }
    }
    fn at(&self, i: usize) -> F {
        match self {
            Self::Table(t) => t[i],
            Self::Chunks(t) => t.fixed(i as u64, 0),
        }
    }
}
impl Verifier {
    /// Discharge a fresh weighted claim directly on the fixed sparse tensor.
    #[cfg_attr(
        feature = "profile-verifier",
        tracing::instrument(name = "Decide program tensor", skip_all)
    )]
    pub fn decide_fresh(&self, q: &TemplateClaim) -> Result<()> {
        self.check_fresh(q, |actual, claimed, label| {
            require(actual == claimed, label)
        })
    }
    pub(super) fn check_fresh<F: Scalar>(
        &self,
        q: &TemplateClaim<F>,
        check_equal: impl FnOnce(F, F, &'static str) -> Result<()>,
    ) -> Result<()> {
        ensure(q.identity == self.id, "tiled coefficient program identity")?;
        let chunk = usize::from(self.program.profile.chunk_bits);
        let [native, boolean, slot, source] = [
            &q.operands.native,
            &q.operands.boolean,
            &q.operands.slot,
            &q.u,
        ]
        .map(|v| Lookup::new(v, chunk));
        let words = self.program.words();
        let mask = (1 << words) - 1;
        let mut sums = vec![[F::ZERO; 8]; self.program.components.len()];
        for e in self.entries() {
            let op = e.channel as usize;
            let row = e.row as usize;
            let w = match op {
                0..=2 => native.at(row),
                3..=5 => boolean.at(row),
                _ => q.operands.gamma[row & mask] * slot.at(row >> words),
            };
            let v = w * source.at(e.column.map_or(1, |x| 2 * x as usize));
            sums[e.component as usize][op] += if e.value() == ONE {
                v
            } else {
                v * F::constant(e.value())
            };
        }
        let value = sums
            .iter()
            .enumerate()
            .map(|(c, terms)| {
                F::dot(terms, &q.operands.scales) * eq_index(&q.z0, c) * eq_index(&q.z, c)
            })
            .sum::<F>();
        check_equal(value, q.value, "tiled coefficient functional")
    }
    pub fn decide_accumulator(&self, q: &Accumulator) -> Result<()> {
        ensure(
            q.program_id == self.id && q.point.len() == self.program.tensor_dimension(),
            "tiled accumulator key or dimension",
        )?;
        let (op, t) = q.point.split_at(3);
        let (a, t) = t.split_at(self.program.output_bits as usize);
        let (u, z) = t.split_at(1 + self.program.input_bits as usize);
        let [a, u] = [a, u].map(|v| Lookup::new(v, self.program.profile.chunk_bits as usize));
        let mut sums = vec![[ZERO; 8]; self.program.components.len()];
        for e in self.entries() {
            let v = a.at(e.row as usize) * u.at(e.column.map_or(1, |x| 2 * x as usize));
            sums[e.component as usize][e.channel as usize] +=
                if e.value() == ONE { v } else { v * e.value() };
        }
        let op = crate::transcript::eq_kernel(op);
        let value = sums
            .iter()
            .enumerate()
            .map(|(c, v)| eq_index(z, c) * crate::transcript::dot(&op, v))
            .sum::<E>();
        require(value == q.value, "tiled accumulator decision")
    }
}
