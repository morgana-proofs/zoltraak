//! The parent evaluates all child functionals in one sumcheck. A child
//! produces an ordered receipt for each authenticated claim. The same record
//! supplies its Fiat–Shamir digest, claimed value and terminal weight.
#[cfg(feature = "prover")]
use super::field::Kernel;
use super::field::{Assembly, Definition};
use super::field::{Builder, Expr, fields, wires};
use super::partition::{BASE, OUTPUT};
use crate::description::WordSource;
use crate::verifier::accumulation::{FOLD_LINK, FOLD_RECORD, FOLD_SEED};
use WordSource::Constant as C;

pub(super) const ROOT: usize = BASE + 1;
const CHILD: usize = ROOT + 1;
const STEP: usize = CHILD + 1;
const OLD_T: usize = STEP + 1;
const NEW_T: usize = OLD_T + 1;
const OLD_K: usize = NEW_T + 1;
const NEW_K: usize = OLD_K + 1;
const ROUND: usize = NEW_K + 1;
pub(super) const END: usize = ROUND + 1;
pub(super) const RECORD: u64 = u64::from_le_bytes(*b"RCSclaim");
const CURSOR: u64 = u64::from_le_bytes(*b"RCSfoldc");
const STATE: usize = 19; // sponge capacity, binding digest, target, T weight, K weight
const DK: usize = 22;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Layout {
    pub components: usize,
    pub a: usize,
    pub x: usize,
    pub z: usize,
    pub slots: usize,
    word_bits: usize,
    pub gamma: usize,
}
impl Layout {
    pub fn from(p: &crate::verifier::Program) -> Self {
        let log = leanvm_verifier::multilinear::log2_ceil;
        Self {
            components: p.components.len(),
            a: p.output_bits.into(),
            x: p.input_bits.into(),
            z: log(p.components.len() as u64),
            slots: log(p
                .components
                .iter()
                .flat_map(|c| c.slots)
                .max()
                .unwrap_or(0)
                .into()),
            word_bits: log(p.tuple_words.into()),
            gamma: p.tuple_words as usize,
        }
    }
    pub fn tensor(self) -> usize {
        4 + self.a + self.x + self.z
    }
    pub fn rows(self) -> usize {
        self.a
    }
    fn dim(self) -> usize {
        self.tensor().max(DK)
    }
    fn record_fields(self, kind: usize) -> usize {
        match kind {
            0 => self.tensor() + 1,
            1 => 2 * self.a + self.slots.max(1) + self.gamma + 8 + 1 + self.x + 2 * self.z + 1,
            2 => DK + 1,
            3 => 24,
            _ => unreachable!(),
        }
    }
}
fn tagged(tag: u64, body: Vec<WordSource>) -> Vec<WordSource> {
    [vec![C(tag)], body].concat()
}
fn duplex(b: &mut Builder, rate: &[WordSource], cap: &[WordSource]) -> Vec<WordSource> {
    let mut v = rate.to_vec();
    v.resize(16, C(0));
    v.extend_from_slice(cap);
    b.permute(v)
}
fn cursor(index: WordSource, p: &[WordSource], s: &[WordSource]) -> Vec<WordSource> {
    tagged(CURSOR, [vec![index], p.to_vec(), s.to_vec()].concat())
}

fn root(layout: Layout) -> Definition {
    let dt = layout.tensor();
    let args = 5 + 2 * (dt + DK + 2);
    let mut b = Builder::new(args, 0);
    let w = wires(0, args);
    b.right.push(tagged(OUTPUT, w.clone()));
    b.nonzero(Expr::word(&w[0]));
    let pt = &w[5..5 + 2 * dt];
    let vt = Expr::pair(&w[5 + 2 * dt..7 + 2 * dt]);
    let pk = &w[7 + 2 * dt..7 + 2 * (dt + DK)];
    let vk = Expr::pair(&w[args - 2..]);
    let common = 2 * dt.min(DK);
    b.same(&pt[..common], &pk[..common]);
    let p = if dt >= DK { pt } else { pk };
    let last = b.advice(STATE);
    // The eventual digest is guessed before the first challenge and checked
    // by the strictly increasing child cursor when it reaches the final index.
    let digest = &last[9..13];
    let seed = b.hash(&[vec![C(FOLD_SEED)], w[1..5].to_vec(), vec![w[0].clone()]].concat());
    let mut iv = w[1..5].to_vec();
    iv.extend_from_slice(digest);
    iv.resize(25, C(0));
    let cap = b.permute(iv)[16..].to_vec();
    let initial = [cap, seed, vec![C(0); 6]].concat();
    b.left.push(cursor(C(0), p, &initial));
    b.right.push(cursor(w[0].clone(), p, &last));
    let mut round = [last[..9].to_vec(), last[13..15].to_vec()].concat();
    for r in p.chunks_exact(2) {
        round = b.call(C(ROUND as u64), [round, r.to_vec()].concat(), 11);
    }
    let p = fields(p);
    let mut t = vec![Expr::pair(&last[15..17]), vt];
    t.extend(p[dt..].iter().cloned().map(Expr::plus_one));
    let mut k = vec![Expr::pair(&last[17..19]), vk];
    k.extend(p[DK..].iter().cloned().map(Expr::plus_one));
    let tv = b.product(t);
    let kv = b.product(k);
    b.zero(Expr::pair(&round[9..11]).add(&tv).add(&kv));
    b.finish(None, vec![])
}
fn child(layout: Layout) -> Definition {
    let n = 2 * layout.dim();
    let args = 1 + n + STATE;
    let mut b = Builder::new(args, 0);
    let w = wires(0, args);
    let p = &w[1..1 + n];
    let mut state = w[1 + n..].to_vec();
    b.right.push(cursor(w[0].clone(), p, &state));
    let next = b.increment(&w[0]);
    // The paired twelve-round Keccak GKR always runs on recursive XMSS nodes.
    for i in 0usize..15 {
        let kind = i.min(3);
        let args = [
            vec![
                w[0].clone(),
                C(i as u64),
                C((OLD_T + kind) as u64),
                C((i < 2) as u64),
            ],
            p.to_vec(),
            state,
        ]
        .concat();
        state = b.call(C(STEP as u64), args, STATE);
    }
    b.left.push(cursor(next, p, &state));
    b.finish(None, vec![])
}
fn step(layout: Layout) -> Definition {
    let n = 2 * layout.dim();
    let args = 4 + n + STATE;
    let mut b = Builder::new(args, STATE);
    let w = wires(0, args);
    let s = &w[4 + n..];
    let record = b.call(
        w[2].clone(),
        [w[..2].to_vec(), w[4..4 + n].to_vec()].concat(),
        8,
    );
    let state = duplex(&mut b, &[], &s[..9]);
    let r = Expr::pair(&state[..2]);
    let digest = b.hash(&[vec![C(FOLD_LINK)], s[9..13].to_vec(), record[..4].to_vec()].concat());
    let v = b.mul(r.clone(), Expr::pair(&record[4..6]));
    let h = b.mul(r, Expr::pair(&record[6..8]));
    let t = b.mul(h.clone(), Expr::word(&w[3]));
    let mut out = state[16..].to_vec();
    out.extend(digest);
    out.extend(b.field(Expr::pair(&s[13..15]).add(&v)));
    out.extend(b.field(Expr::pair(&s[15..17]).add(&t)));
    out.extend(b.field(Expr::pair(&s[17..19]).add(&h).add(&t)));
    b.finish(Some(STEP), out)
}
fn round() -> Definition {
    // Advance the nine capacity words and the previous value at the prescribed coordinate.
    let mut b = Builder::new(13, 11);
    let w = wires(0, 13);
    let coeff = b.advice(4);
    let rate = [&coeff[..2], &[C(0), C(1)], &coeff[2..], &[C(0), C(1)]].concat();
    let out = duplex(&mut b, &rate, &w[..9]);
    b.same(&w[11..], &out[..2]);
    let r = Expr::pair(&out[..2]);
    let q = Expr::pair(&coeff[2..]);
    let rq = b.mul(r.clone(), q.clone());
    let tail = b.mul(r, Expr::pair(&w[9..11]).add(&q).add(&rq));
    let v = b.field(Expr::pair(&coeff[..2]).add(&tail));
    b.finish(Some(ROUND), [out[16..].to_vec(), v].concat())
}
fn round_weight(b: &mut Builder, q: &[Expr], p: &[Expr]) -> Expr {
    let old = b.eq_table(&q[6..11]);
    let new = b.eq_table(&p[6..11]);
    let beta = &q[11];
    let mut dots = Vec::new();
    for shift in [0, 4, 3] {
        let a = (0..25)
            .map(|l| old[leanvm_verifier::keccak::along(64 * l, shift) / 64].clone())
            .collect::<Vec<_>>();
        dots.push(b.dot(&a, &new[..25]));
    }
    let inner = b.mul(beta.clone(), dots.pop().unwrap()).add(&dots[1]);
    let lane = b.mul(beta.clone(), inner).add(&dots[0]);
    let bits = b.eq(&q[..6], &p[..6]);
    let input = b.eq(&q[12..23], &p[11..22]);
    b.product([lane, bits, input])
}
fn tensor_weight(b: &mut Builder, layout: Layout, q: &[Expr], p: &[Expr]) -> Expr {
    let (op, r) = p.split_at(3);
    let (a, r) = r.split_at(layout.a);
    let (u, z) = r.split_at(1 + layout.x);
    let (native, q) = q.split_at(layout.a);
    let (boolean, q) = q.split_at(layout.a);
    let (slot, q) = q.split_at(layout.slots.max(1));
    let (gamma, q) = q.split_at(layout.gamma);
    let (scales, q) = q.split_at(8);
    let (src, q) = q.split_at(u.len());
    let (z0, z1) = q.split_at(z.len());
    let source = b.eq(src, u);
    let mut triple = Vec::new();
    for ((x, y), r) in z0.iter().zip(z1).zip(z) {
        let lo = b.product([
            x.clone().plus_one(),
            y.clone().plus_one(),
            r.clone().plus_one(),
        ]);
        let hi = b.product([x.clone(), y.clone(), r.clone()]);
        triple.push(lo.add(&hi));
    }
    let op = b.eq_table(op);
    let wn = b.dot(&op[..3], &scales[..3]);
    let wb = b.dot(&op[3..6], &scales[3..6]);
    let wt = b.dot(&op[6..], &scales[6..]);
    let en = b.eq(a, native);
    let eb = b.eq(a, boolean);
    let mut sum = b.mul(wn, en).add(&b.mul(wb, eb));
    let w = layout.word_bits;
    let s = layout.slots;
    let table = b.eq_table(&a[..w]);
    let g = b.dot(gamma, &table[..gamma.len()]);
    let sl = b.eq(&slot[..s], &a[w..w + s]);
    let tuple = b.product(
        [wt, g, sl].into_iter().chain(
            slot[s..]
                .iter()
                .chain(&a[w + s..])
                .cloned()
                .map(Expr::plus_one),
        ),
    );
    sum = sum.add(&tuple);
    b.product([source, sum].into_iter().chain(triple))
}
fn record(layout: Layout, kind: usize) -> Definition {
    let args = 2 + 2 * layout.dim();
    let mut b = Builder::new(args, 8);
    let w = wires(0, args);
    let n = layout.record_fields(kind);
    let raw = b.advice(2 * n);
    let digest = b.hash(
        &[
            vec![C(FOLD_RECORD), C(kind as u64), C(n as u64)],
            raw.clone(),
        ]
        .concat(),
    );
    // Only the child verifier may produce this receipt for a real child.
    b.right
        .push(tagged(RECORD, [w[..2].to_vec(), digest.clone()].concat()));
    let p = fields(&w[2..]);
    let q = fields(&raw[..raw.len() - 2]);
    let weight = match kind {
        0 => b.eq(&q, &p[..layout.tensor()]),
        1 => tensor_weight(&mut b, layout, &q, &p[..layout.tensor()]),
        2 => b.eq(&q, &p[..DK]),
        3 => round_weight(&mut b, &q, &p[..DK]),
        _ => unreachable!(),
    };
    let weight = b.field(weight);
    b.finish(
        Some(OLD_T + kind),
        [digest, raw[raw.len() - 2..].to_vec(), weight].concat(),
    )
}
pub(super) struct Fold {
    #[cfg(feature = "prover")]
    layout: Layout,
    #[cfg(feature = "prover")]
    kernels: Vec<Kernel>,
}
impl Fold {
    pub fn build(p: &mut Assembly, layout: Layout) -> Self {
        assert_eq!(p.len(), ROOT);

        let components = [
            root(layout),
            child(layout),
            step(layout),
            record(layout, 0),
            record(layout, 1),
            record(layout, 2),
            record(layout, 3),
            round(),
        ];
        let kernels: Vec<_> = components.into_iter().map(|d| p.add(d)).collect();
        #[cfg(not(feature = "prover"))]
        let _ = kernels;
        Self {
            #[cfg(feature = "prover")]
            layout,
            #[cfg(feature = "prover")]
            kernels,
        }
    }
}

#[cfg(feature = "prover")]
impl Fold {
    pub(super) fn frames(
        &self,
        verifier: &crate::Verifier,
        children: &[crate::verifier::FoldChild],
        proof: &crate::Proof,
        pair: &crate::verifier::MatrixPair,
    ) -> crate::Result<Vec<Vec<Vec<u64>>>> {
        use crate::verifier::accumulation::hash_words;
        use crate::{Error, Result};
        if children.is_empty() || children.iter().any(|c| c.fresh.keccak.len() != 12) {
            return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "expected active recursive XMSS children"));
        }
        let records = children
            .iter()
            .map(|child| {
                child
                    .records()
                    .into_iter()
                    .map(|(_, v)| v.into_iter().flat_map(|e| [e.c0, e.c1]).collect::<Vec<_>>())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        struct Witness<'a> {
            fold: &'a Fold,
            records: &'a [Vec<Vec<u64>>],
            scalars: &'a [crate::E],
            round: usize,
            frames: Vec<Vec<Vec<u64>>>,
            state: Vec<u64>,
        }
        impl Witness<'_> {
            fn call(&mut self, id: usize, args: &[u64]) -> Result<Vec<u64>> {
                if id == super::partition::PERM {
                    return super::permutation_frame(&mut self.frames, id, args);
                }
                let advice = match id {
                    OLD_T..=NEW_K => self.records[args[0] as usize][args[1] as usize].clone(),
                    ROUND => {
                        let at = 2 * self.round;
                        self.round += 1;
                        self.scalars
                            .get(at..at + 2)
                            .ok_or(Error::must_not_happen(crate::ErrorPath::Aggregation, "fold round missing"))?
                            .iter()
                            .flat_map(|e| [e.c0, e.c1])
                            .collect()
                    }
                    ROOT => self.state.clone(),
                    CHILD | STEP => vec![],
                    _ => return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "unknown fold component")),
                };
                let (f, out) =
                    self.fold.kernels[id - ROOT].run(args, &advice, |i, w| self.call(i, w))?;
                f.emit(id, &mut self.frames);
                if id == STEP {
                    self.state.clone_from(&out);
                }
                Ok(out)
            }
        }
        let key = verifier.program_id().words();
        let count = children.len() as u64;
        let digest = crate::error::rejection_result(verifier.node_fold_digest(children), "invalid fold children")?.words();
        let seed = hash_words(&[&[FOLD_SEED][..], &key, &[count]].concat()).words();
        let mut iv = [0; 25];
        iv[..4].copy_from_slice(&key);
        iv[4..8].copy_from_slice(&digest);
        keccak256::keccak_f(&mut iv);
        // The fold is a scalar-only sumcheck with exactly two messages per round and two terminal values.
        let (records_bytes, rest) = proof.as_chunks::<16>();
        if !rest.is_empty() || records_bytes.len() != 2 * self.layout.tensor().max(DK) + 2 {
            return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "recursive fold stream length"));
        }
        let scalars: Vec<_> = records_bytes
            .iter()
            .map(|b| {
                crate::E::new(
                    u64::from_le_bytes(b[..8].try_into().unwrap()),
                    u64::from_le_bytes(b[8..].try_into().unwrap()),
                )
            })
            .collect();
        let mut v = Witness {
            fold: self,
            records: &records,
            scalars: &scalars,
            round: 0,
            frames: vec![vec![]; verifier.program().components.len()],
            state: [&iv[16..], &seed, &[0; 6]].concat(),
        };
        let pt = if self.layout.tensor() >= DK {
            &pair.tensor.point[..]
        } else {
            &pair.keccak_point[..]
        };
        let p = pt.iter().flat_map(|x| [x.c0, x.c1]).collect::<Vec<_>>();
        for i in 0..children.len() {
            v.call(CHILD, &[&[i as u64][..], &p, &v.state].concat())?;
        }
        if v.state[9..13] != digest {
            return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "recursive fold binding digest"));
        }
        let mut args = super::public_input(verifier.program_id(), 0, pair);
        args[0] = count;
        v.call(ROOT, &args)?;
        if scalars.len() != 2 * v.round + 2
            || scalars[2 * v.round..] != [pair.tensor.value, pair.keccak_value]
        {
            return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "recursive fold terminal stream"));
        }
        Ok(v.frames)
    }
}
