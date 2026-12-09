//! One quadratic sumcheck for both fixed matrices and every child of a node.
use super::{Accumulator, ChildObligations, Verifier, round_matrix, sumcheck};
use crate::transcript::{ONE, ProofTranscript, ZERO, eq_eval, eq_index};
use crate::{Digest, E, Proof, error::{must_not_happen, require_predicate, transcript_control}, ErrorPath};
use super::{Predicate, Verification};
use std::ops::ControlFlow::Continue;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatrixPair {
    pub tensor: Accumulator,
    pub keccak_point: [E; round_matrix::MATRIX_BITS],
    pub keccak_value: E,
}

#[derive(Clone, Debug)]
pub struct FoldChild {
    pub inherited: MatrixPair,
    pub fresh: ChildObligations,
}

pub(crate) const FOLD_SEED: u64 = u64::from_le_bytes(*b"RCSfold1");
pub(crate) const FOLD_LINK: u64 = u64::from_le_bytes(*b"RCSlink1");
pub(crate) const FOLD_RECORD: u64 = u64::from_le_bytes(*b"RCSrec01");

pub(crate) fn hash_words(words: &[u64]) -> Digest {
    let mut h = keccak256::Hasher::new();
    for word in words {
        h.update(&word.to_le_bytes());
    }
    Digest(h.finalize())
}
pub(crate) fn record_digest(kind: usize, data: &[E]) -> Digest {
    let words = [FOLD_RECORD, kind as u64, data.len() as u64]
        .into_iter()
        .chain(data.iter().flat_map(|x| [x.c0, x.c1]))
        .collect::<Vec<_>>();
    hash_words(&words)
}
impl FoldChild {
    /// The two T claims precede the inherited K claim and the twelve rounds.
    pub(super) fn arity(&self) -> usize {
        3 + self.fresh.keccak.len()
    }
    // The program key fixes every segment of the fresh tensor record, including
    // the independently sampled tuple coefficients. The scalar is last on every record.
    pub(crate) fn records(&self) -> Vec<(usize, Vec<E>)> {
        let old = &self.inherited;
        let t = &self.fresh.tensor;
        let mut out = vec![
            (0, [&old.tensor.point[..], &[old.tensor.value]].concat()),
            (
                1,
                [
                    &t.operands.native[..],
                    &t.operands.boolean,
                    &t.operands.slot,
                    &t.operands.gamma,
                    &t.operands.scales,
                    &t.u,
                    &t.z0,
                    &t.z,
                    &[t.value],
                ]
                .concat(),
            ),
            (2, [&old.keccak_point[..], &[old.keccak_value]].concat()),
        ];
        out.extend(
            self.fresh
                .keccak
                .iter()
                .map(|q| (3, [&q.output[..], &[q.beta], &q.input, &[q.value]].concat())),
        );
        out
    }
    fn values(&self) -> impl Iterator<Item = E> + '_ {
        [
            self.inherited.tensor.value,
            self.fresh.tensor.value,
            self.inherited.keccak_value,
        ]
        .into_iter()
        .chain(self.fresh.keccak.iter().map(|q| q.value))
    }
}

impl MatrixPair {
    pub(crate) fn neutral(id: Digest, dimension: usize, output_bits: usize) -> Self {
        let mut point = vec![ZERO; dimension];
        let source = 3 + output_bits;
        point[source..source + 2].fill(ONE);
        let mut keccak_point = [ZERO; round_matrix::MATRIX_BITS];
        for (i, bit) in keccak_point[..round_matrix::WIRE_BITS]
            .iter_mut()
            .enumerate()
        {
            *bit = E::new((1600 >> i) & 1, 0);
        }
        Self {
            tensor: Accumulator {
                program_id: id,
                point,
                value: ZERO,
            },
            keccak_point,
            keccak_value: ZERO,
        }
    }
}
impl Verifier {
    /// Canonical direct-leaf claims. Odd source column 3 lies outside the
    /// affine column and all genuine T columns, and Keccak row 1600 is zero.
    pub fn empty_matrix_pair(&self) -> MatrixPair {
        if self.program.input_bits < 1 {
            must_not_happen(ErrorPath::Verification, "empty tensor point requires a source axis");
        }
        MatrixPair::neutral(
            self.id,
            self.program.tensor_dimension(),
            self.program.output_bits.into(),
        )
    }

    pub fn decide_pair(&self, q: &MatrixPair) -> Predicate {
        self.decide_accumulator(&q.tensor)
            && round_matrix::evaluate(&q.keccak_point) == q.keccak_value
    }

    pub(crate) fn node_fold_digest(&self, children: &[FoldChild]) -> Verification<Digest> {
        require_predicate(!children.is_empty())?;
        let p = &self.program;
        let mut digest =
            hash_words(&[&[FOLD_SEED][..], &self.id.words(), &[children.len() as u64]].concat());
        for child in children {
            let old = &child.inherited.tensor;
            let fresh = &child.fresh.tensor;
            require_predicate(old.program_id == self.id
                    && fresh.program_id() == self.id
                    && old.point.len() == p.tensor_dimension())?;
            let o = &fresh.operands;
            require_predicate(o.native.len() == usize::from(p.output_bits)
                    && o.boolean.len() == o.native.len()
                    && o.slot.len() == p.slots().max(1)
                    && o.gamma.len() == p.tuple_words as usize
                    && fresh.u.len() == 1 + usize::from(p.input_bits)
                    && fresh.z0.len() == p.z()
                    && fresh.z.len() == p.z())?;
            require_predicate(matches!(child.fresh.keccak.len(), 0 | 12))?;
            for (kind, data) in child.records() {
                let record = record_digest(kind, &data);
                digest = hash_words(&[&[FOLD_LINK][..], &digest.words(), &record.words()].concat());
            }
        }
        Continue(digest)
    }

    pub fn fold_children(&self, children: &[FoldChild], proof: &Proof) -> Verification<MatrixPair> {
        let mut t = ProofTranscript::new(proof, self.id, self.node_fold_digest(children)?, true);
        let weights = t.samples(children.iter().map(FoldChild::arity).sum());
        let target = children
            .iter()
            .flat_map(FoldChild::values)
            .zip(&weights)
            .map(|(x, w)| x * *w)
            .sum::<E>();
        let dt = self.program.tensor_dimension();
        let dk = round_matrix::MATRIX_BITS;
        let check = sumcheck::verify(&mut t, target, dt.max(dk), 2)?;
        let [vt, vk] = [transcript_control(t.next_scalar())?, transcript_control(t.next_scalar())?];
        transcript_control(t.finish())?;
        let pt = &check.point[..dt];
        let pk = &check.point[..dk];
        let mut weights = weights.as_slice();
        let (mut ht, mut hk) = (ZERO, ZERO);
        for child in children {
            let (w, rest) = weights.split_at(child.arity());
            weights = rest;
            ht += w[0] * eq_eval(&child.inherited.tensor.point, pt)
                + w[1] * child.fresh.tensor.weight(&self.program, pt);
            hk += w[2] * eq_eval(&child.inherited.keccak_point, pk);
            hk += child
                .fresh
                .keccak
                .iter()
                .zip(&w[3..])
                .map(|(q, v)| *v * q.weight(pk))
                .sum::<E>();
        }
        require_predicate(check.value
                == ht * vt * eq_index(&check.point[dt..], 0)
                    + hk * vk * eq_index(&check.point[dk..], 0))?;
        Continue(MatrixPair {
            tensor: Accumulator {
                program_id: self.id,
                point: pt.to_vec(),
                value: vt,
            },
            keccak_point: pk.try_into().expect("fixed Keccak dimension"),
            keccak_value: vk,
        })
    }
}
