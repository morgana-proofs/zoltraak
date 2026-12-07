//! One program-bound functional of T and the §14 reduction to a single point.
use super::{
    Verifier,
    shape::{CHANNELS, Program, ensure},
};
use crate::{
    Digest, E, Proof, Result,
    error::require,
    transcript::{ONE, ProofTranscript, ZERO, eq_eval, eq_index},
    verifier::sumcheck,
};

/// Local operand weights. Tuple coordinates occupy the low word bits of a,
/// followed by the slot. A virtual final product-tree selector may exceed
/// the actual slot width and contributes its zero-padding factor here.
#[derive(Clone, Debug)]
pub(super) struct Operands {
    pub native: Vec<E>,
    pub boolean: Vec<E>,
    pub slot: Vec<E>,
    pub gamma: Vec<E>,
    pub scales: [E; 8],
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
pub struct TemplateClaim {
    pub(super) identity: Digest,
    pub(super) operands: Operands,
    pub(super) u: Vec<E>,
    pub(super) z0: Vec<E>,
    pub(super) z: Vec<E>,
    pub value: E,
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
enum Lookup {
    Table(Vec<E>),
    Chunks(super::tiling::Suffix),
}
impl Lookup {
    fn new(p: &[E], chunk: usize) -> Self {
        if p.len() <= 16 {
            Self::Table(crate::transcript::eq_kernel(p))
        } else {
            Self::Chunks(super::tiling::Suffix::new(p, chunk))
        }
    }
    fn at(&self, i: usize) -> E {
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
        let mut sums = vec![[ZERO; 8]; self.program.components.len()];
        for e in self.entries() {
            let op = e.channel as usize;
            let row = e.row as usize;
            let w = match op {
                0..=2 => native.at(row),
                3..=5 => boolean.at(row),
                _ => q.operands.gamma[row & mask] * slot.at(row >> words),
            };
            let v = w * source.at(e.column.map_or(1, |x| 2 * x as usize));
            sums[e.component as usize][op] += if e.value() == ONE { v } else { v * e.value() };
        }
        let value = sums
            .iter()
            .enumerate()
            .map(|(c, terms)| {
                crate::transcript::dot(terms, &q.operands.scales)
                    * eq_index(&q.z0, c)
                    * eq_index(&q.z, c)
            })
            .sum::<E>();
        require(value == q.value, "tiled coefficient functional")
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
    /// One degree-two sumcheck for all inherited points and fresh functionals.
    pub fn fold(
        &self,
        inherited: &[Accumulator],
        fresh: &[TemplateClaim],
        proof: &Proof,
    ) -> Result<Accumulator> {
        let dim = self.program.tensor_dimension();
        let digest = self.fold_digest(inherited, fresh)?;
        let mut t = ProofTranscript::new(proof, self.id, digest, true);
        let weights = t.samples(inherited.len() + fresh.len());
        let target = inherited
            .iter()
            .map(|q| q.value)
            .chain(fresh.iter().map(|q| q.value))
            .zip(&weights)
            .map(|(q, &w)| q * w)
            .sum::<E>();
        let terminal = sumcheck::verify(&mut t, target, dim, 2)?;
        let value = t.next_scalar()?;
        let point = terminal.point;
        let h = inherited
            .iter()
            .map(|q| eq_eval(&q.point, &point))
            .chain(fresh.iter().map(|q| q.weight(&self.program, &point)))
            .zip(weights)
            .map(|(x, w)| x * w)
            .sum::<E>();
        require(terminal.value == h * value, "tiled accumulator sumcheck")?;
        t.finish()?;
        Ok(Accumulator {
            program_id: self.id,
            point,
            value,
        })
    }
    pub(super) fn fold_digest(
        &self,
        old: &[Accumulator],
        fresh: &[TemplateClaim],
    ) -> Result<Digest> {
        ensure(
            !old.is_empty() || !fresh.is_empty(),
            "empty tiled accumulation",
        )?;
        let mut bytes = b"Morglir/tiled-RCS/0.2/fold\0".to_vec();
        bytes.extend((old.len() as u64).to_le_bytes());
        bytes.extend((fresh.len() as u64).to_le_bytes());
        let mut fields = |v: &[E]| {
            bytes.extend((v.len() as u64).to_le_bytes());
            for x in v {
                bytes.extend(x.c0.to_le_bytes());
                bytes.extend(x.c1.to_le_bytes());
            }
        };
        for q in old {
            ensure(
                q.program_id == self.id && q.point.len() == self.program.tensor_dimension(),
                "tiled inherited accumulator",
            )?;
            fields(&q.point);
            fields(&[q.value]);
        }
        for q in fresh {
            ensure(q.identity == self.id, "tiled fresh accumulator")?;
            for v in [
                &q.operands.native,
                &q.operands.boolean,
                &q.operands.slot,
                &q.operands.gamma,
                &q.u,
                &q.z0,
                &q.z,
            ] {
                fields(v);
            }
            fields(&q.operands.scales);
            fields(&[q.value]);
        }
        Ok(Digest(keccak256::hash(&bytes)))
    }
}
