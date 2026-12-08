//! The child's common native/Boolean layer and permutation frontier share
//! challenges with the twelfth chi layer. Coordinates travel in short, typed
//! records so the width of a program tuple never depends on its own gamma list.
#[cfg(feature = "prover")]
use super::field::Kernel;
use super::field::{Assembly, Backend, Definition};
use super::{
    field::{Builder, Expr, encode, fields, packed, port, sum, table, wires},
    fold::Layout,
    header, keccak, shape,
    transcript::{self, Cursor},
};
use crate::{
    E,
    description::WordSource,
    transcript::{ONE, grinding_bits},
};
use WordSource::Constant as C;
use leanvm_verifier::keccak::{PRODUCT_BITS, RMFE_PROJECT};

const INIT: usize = transcript::END;
const COUNT: usize = INIT + 1;
const ROW: usize = COUNT + 1;
const BINARY: usize = ROW + 1;
const QUAD: usize = BINARY + 1;
const PRODUCT_ROUND: usize = QUAD + 1;
const IDLE_ROUND: usize = PRODUCT_ROUND + 1;
pub(super) const END: usize = IDLE_ROUND + 1;
pub(super) const SIZE: u64 = u64::from_le_bytes(*b"RCScsize");
const DEGREE: u64 = u64::from_le_bytes(*b"RCSfdeg1");
const BOUND: u64 = u64::from_le_bytes(*b"RCSbnd02");
pub(super) const TREE: u64 = u64::from_le_bytes(*b"RCSpgkr1");
pub(super) const PARAMETERS: u64 = u64::from_le_bytes(*b"RCSparam");
pub(super) const NEXT: u64 = u64::from_le_bytes(*b"RCSqcurs");
const MAX_Y: usize = 24;
pub(super) fn publish(b: &mut Builder, id: &WordSource, kind: u64, v: &[Expr], send: bool) {
    for (j, list) in v.chunks(8).enumerate() {
        let words = packed(b, list);
        let msg = port(PARAMETERS, &[&[id.clone(), C(kind), C(j as u64)], &words]);
        if send {
            b.left.push(msg);
        } else {
            b.right.push(msg);
        }
    }
}
pub(super) fn parameter(b: &mut Builder, id: &WordSource, kind: u64, len: usize) -> Vec<Expr> {
    let raw = b.advice(2 * len);
    let v = fields(&raw);
    publish(b, id, kind, &v, false);
    v
}
fn natural_add(b: &mut Builder, a: &[Expr], c: &[Expr]) -> Vec<Expr> {
    let mut carry = Expr::default();
    let mut out = vec![];
    for (x, y) in a.iter().zip(c) {
        let d = x.clone().add(y);
        out.push(d.clone().add(&carry));
        let g = b.mul(x.clone(), y.clone());
        carry = g.add(&b.mul(carry, d));
    }
    b.zero(carry);
    out
}
/// Binary representation of the larger permutation side. The last (most
/// significant) unequal bit decides which natural integer is larger.
fn degree_bits(l: Layout) -> usize {
    // One entry, at most u32::MAX ROM rows, and every fixed component
    // contributing at most 2^slots factors to each of its 2^MAX_Y rows.
    (1u128 + (u32::MAX as u128) + ((l.components as u128) << (MAX_Y + l.slots))).ilog2() as usize
        + 1
}
fn fingerprint_grind(b: &mut Builder, totals: &[WordSource], width: usize) -> WordSource {
    let left = b.bits(&totals[0], width);
    let right = b.bits(&totals[1], width);
    let mut choose = Expr::default();
    for (a, c) in left.iter().zip(&right) {
        let different = a.clone().add(c);
        let take = b.mul(different, choose.clone().add(a));
        choose = Expr::word(&b.base(choose.add(&take)));
    }
    let mut nonzero = Expr::default();
    let mut strength = Expr::default();
    for (j, (l, r)) in left.into_iter().zip(right).enumerate() {
        let pick = b.mul(choose.clone(), l.add(&r));
        let bit = r.add(&pick);
        let exact = grinding_bits(1u128 << j);
        let higher = grinding_bits((1u128 << j) + 1);
        let next = nonzero
            .clone()
            .scale(E::new((exact ^ higher).into(), 0))
            .add(&Expr::lit(E::new(exact.into(), 0)));
        let change = b.mul(bit.clone(), strength.clone().add(&next));
        strength = Expr::word(&b.base(strength.add(&change)));
        let add = b.mul(bit, nonzero.clone().plus_one());
        nonzero = Expr::word(&b.base(nonzero.add(&add)));
    }
    b.base(strength)
}
fn count(mode: Backend, l: Layout) -> Definition {
    if mode == Backend::Dsl {
        use crate::dsl::typed::{ComponentBuilder, Word, lower_with};

        let definition = lower_with(8, |b| {
            let w = b.input_words::<8>();
            b.receive_words(shape::POPULATION, &w[..6]);
            b.receive_words(DEGREE, &[w[0], w[1], w[6], w[7]]);
            let [next] = b.add_words32([&w[1]], [&Word::constant(1)]);
            b.assert_words_unsigned([&w[2]], (MAX_Y + 1) as u8);
            let width = u8::try_from(degree_bits(l)).expect("permutation degree width");
            assert!(MAX_Y + l.slots < usize::from(width));
            let totals: [Word<'_>; 2] = std::array::from_fn(|side| {
                let slots = w[4 + side];
                b.assert_words_unsigned([&slots], (l.slots + 1) as u8);
                let mut degree = w[6 + side];
                for i in 0..=l.slots {
                    let [partial] = b.mask_words([&slots.bit(i as u8)], [&w[2]]);
                    // count has at most MAX_Y+1 bits, so rotation is an exact left shift.
                    let [shifted] = b.rotate_words_left([&partial], i as u32);
                    [degree] = b.add_words_bounded([&degree], [&shifted], width);
                }
                degree
            });
            b.send_words(DEGREE, &[w[0], next, totals[0], totals[1]]);
            b.return_words(&totals);
        }).expect("valid permutation count definition");
        return Definition::word(None, 8, 2, definition);
    }
    // child, index, count, instance width, two slot counts, degree sums
    let mut b = Builder::new(mode, 8, 2);
    let w = wires(0, 8);
    b.right.push(port(shape::POPULATION, &[&w[..6]]));
    b.right.push(port(DEGREE, &[&w[..2], &w[6..]]));
    let next = b.increment(&w[1]);
    let cb = b.bits(&w[2], MAX_Y + 1);
    let mut totals = vec![];
    for side in 0..2 {
        let slots = b.bits(&w[4 + side], l.slots + 1);
        let mut degree = b.bits(&w[6 + side], degree_bits(l));
        for (i, s) in slots.into_iter().enumerate() {
            let mut row = vec![Expr::default(); degree_bits(l)];
            for (j, n) in cb.iter().enumerate() {
                row[i + j] = b.mul(s.clone(), n.clone());
            }
            degree = natural_add(&mut b, &degree, &row);
            // Materialize the bits before the next addition.
            for v in &mut degree {
                *v = Expr::word(&b.base(v.clone()));
            }
        }
        totals.push(b.base(encode(&degree, |i| 1 << i)));
    }
    b.left.push(port(DEGREE, &[&[w[0].clone(), next], &totals]));
    b.finish(None, totals)
}
fn row(mode: Backend) -> Definition {
    // child,row,the actual eight rebased statement words,beta,gamma[0..10],accumulator
    let n = 10 + 2 * 12;
    let mut b = Builder::new(mode, n, 2);
    let w = wires(0, n);
    b.right
        .push(port(header::BOUNDARY, &[&[w[0].clone(), C(2)], &w[1..10]]));
    let g = fields(&w[10..]);
    let mut h = g[0].clone().add(&g[1].clone().scale(E::new(2, 0)));
    for (v, weight) in w[1..10].iter().zip(&g[2..11]) {
        h = h.add(&b.mul(Expr::word(v), weight.clone()));
    }
    let next = b.increment(&w[1]);
    let acc = b.mul(h, g[11].clone());
    let result = b.field(acc);
    b.right.push(port(BOUND, &[&w[..2], &w[10..]]));
    b.left.push(port(
        BOUND,
        &[&[w[0].clone(), next], &w[10..n - 2], &result],
    ));
    b.finish(None, result)
}
fn local_query(b: &mut Builder, cur: &mut Cursor, l: Layout, yy: &[Expr]) -> Vec<Expr> {
    let bits = b.base(encode(yy, |i| {
        u64::from(grinding_bits((l.a + i + l.z) as u128))
    }));
    let mut p = vec![cur.io(b, Expr::lit(ONE), false, bits)];
    p.extend((1..l.a).map(|_| cur.sample(b, 0)));
    p.extend((0..MAX_Y).map(|j| cur.io(b, sum(&yy[j + 1..]), false, C(0))));
    p.extend((0..l.z).map(|_| cur.sample(b, 0)));
    p
}
fn init(mode: Backend, l: Layout) -> Definition {
    let mut b = Builder::new(mode, 4, 5);
    let w = wires(0, 4); // child,D,y,Keccak count
    b.right.push(port(SIZE, &[&w]));
    b.right.push(port(
        transcript::BEGIN,
        &[&[w[0].clone(), w[3].clone(), C(0)]],
    ));
    let mut cur = Cursor {
        child: w[0].clone(),
        at: C(0),
    };
    let yy = table(&mut b, &w[2], 5);
    let tau = local_query(&mut b, &mut cur, l, &yy);
    publish(&mut b, &w[0], 0, &tau, true);
    let q = local_query(&mut b, &mut cur, l, &yy);
    publish(&mut b, &w[0], 1, &q, true);
    let co = (0..PRODUCT_BITS)
        .map(|_| cur.read(&mut b))
        .collect::<Vec<_>>();
    let mu = b.eq_table(&q[l.a..l.a + 4]);
    let pr = (0..PRODUCT_BITS)
        .map(|i| {
            sum(&(0..16)
                .filter(|j| RMFE_PROJECT[*j] >> i & 1 != 0)
                .map(|j| mu[j].clone())
                .collect::<Vec<_>>())
        })
        .collect::<Vec<_>>();
    let z = b.dot(&pr, &co);
    b.zero(z);
    let xi = cur.sample(&mut b, grinding_bits((PRODUCT_BITS - 1) as u128));
    let mu = keccak::embed(&mut b, &xi);
    let bit = keccak::poly(&mut b, &co, &xi);
    publish(&mut b, &w[0], 2, &[mu, vec![bit]].concat(), true);
    let public = b.advice(5 + 2 * (l.tensor() + 24));
    b.right
        .push(port(header::BOUNDARY, &[&[w[0].clone(), C(0)], &public]));
    let degree = b.advice(2); // final natural sums on the two permutation sides
    let base = b.increment(&public[0]);
    b.left
        .push(port(DEGREE, &[&[w[0].clone(), C(0), base, C(0)]]));
    b.right.push(port(
        DEGREE,
        &[&[w[0].clone(), C(l.components as u64)], &degree[..2]],
    ));
    let strength = fingerprint_grind(&mut b, &degree, degree_bits(l));
    let mut gamma = vec![cur.io(&mut b, Expr::lit(ONE), false, strength)];
    gamma.extend((1..l.gamma).map(|_| cur.sample(&mut b, 0)));
    publish(&mut b, &w[0], 3, &gamma, true);
    let beta = cur.sample(&mut b, 0);
    publish(&mut b, &w[0], 4, std::slice::from_ref(&beta), true);
    let roots = [cur.read(&mut b), cur.read(&mut b)];
    // entry id is zero. Child statements have no mutable boundary RAM.
    let mut external = beta.clone();
    for (a, g) in public.iter().zip(&gamma[2..]) {
        external = external.add(&b.mul(Expr::word(a), g.clone()));
    }
    let begin = b.mul(roots[0].clone(), external);
    let coeff = packed(&mut b, &[vec![beta], gamma[..10].to_vec()].concat());
    let begin = b.field(begin);
    let end = b.field(roots[1].clone());
    b.left
        .push(port(BOUND, &[&[w[0].clone(), C(0)], &coeff, &begin]));
    b.right.push(port(
        BOUND,
        &[&[w[0].clone(), public[0].clone()], &coeff, &end],
    ));
    let vars = b.base(encode(&yy, |v| (v + l.z + l.slots - 1) as u64));
    let max = MAX_Y + l.z + l.slots - 1;
    let roots = packed(&mut b, &roots);
    b.left.push(port(
        TREE,
        &[
            &[w[0].clone(), vars, C(0), cur.at.clone()],
            &vec![C(0); 2 * max],
            &roots,
        ],
    ));
    b.left.push(port(NEXT, &[&w, &[C(0)]]));
    b.finish(None, [vec![cur.at], roots].concat())
}
fn prod_round(mode: Backend, active: bool) -> Definition {
    // The caller binds activity in the target ID. An idle coordinate preserves the claim and cursor.
    let mut b = Builder::new(mode, 6, 5);
    let w = wires(0, 6);
    if !active {
        return b.finish(
            Some(IDLE_ROUND),
            [vec![w[1].clone(), C(0), C(0)], w[4..].to_vec()].concat(),
        );
    }
    let mut cur = Cursor {
        child: w[0].clone(),
        at: w[1].clone(),
    };
    let tail = (0..4).map(|_| cur.read(&mut b)).collect::<Vec<_>>();
    let r = cur.sample(&mut b, 0);
    let q = Expr::pair(&w[2..4]);
    let old = Expr::pair(&w[4..]);
    let c = b.mul(q, sum(&tail)).add(&old);
    let val = keccak::poly(&mut b, &[vec![c], tail].concat(), &r);
    let out = [vec![cur.at], b.field(r), b.field(val)].concat();
    b.finish(Some(PRODUCT_ROUND), out)
}
fn layer(mode: Backend, l: Layout, k: usize) -> Definition {
    let max = MAX_Y + l.z + l.slots - 1;
    let n = 4 + 2 * max + 4;
    let mut b = Builder::new(mode, n, 1 + 2 * max + 4);
    let w = wires(0, n);
    b.right.push(port(TREE, &[&w]));
    let remaining = table(&mut b, &w[1], 6);
    let it = table(&mut b, &w[2], 6);
    b.zero(sum(&remaining[..k]));
    b.zero(sum(&remaining[max + 1..]));
    b.zero(sum(&it[max - k + 1..]));
    b.zero(sum(&(0..64)
        .filter(|i| i % 2 != k % 2)
        .map(|i| remaining[i].clone())
        .collect::<Vec<_>>()));
    if k == 1 {
        b.zero(Expr::word(&w[2]));
    }
    let mut cur = Cursor {
        child: w[0].clone(),
        at: w[3].clone(),
    };
    let bta = cur.sample(&mut b, 0);
    let vals = fields(&w[n - 4..]);
    let mut check = b.mul(bta.clone(), vals[1].clone()).add(&vals[0]);
    let mut p = vec![];
    if k == 2 {
        for j in 0..max - k {
            let target = b.base(
                sum(&it[j + 1..])
                    .scale(E::new((IDLE_ROUND ^ PRODUCT_ROUND) as u64, 0))
                    .add(&Expr::lit(E::new(IDLE_ROUND as u64, 0))),
            );
            let ep = &w[4 + 2 * j..6 + 2 * j];
            let co = b.field(check);
            let call = b.call(
                target,
                [vec![w[0].clone(), cur.at], ep.to_vec(), co].concat(),
                5,
            );
            cur.at = call[0].clone();
            p.push(Expr::pair(&call[1..3]));
            check = Expr::pair(&call[3..]);
        }
    } else {
        p.resize(max - k, Expr::default());
    }
    let children: [Vec<Expr>; 2] =
        std::array::from_fn(|_| (0..(1 << k)).map(|_| cur.read(&mut b)).collect());
    let [left, right] = children.clone().map(|a| b.product(a));
    let mix = b.mul(bta, right).add(&left);
    b.zero(mix.add(&check));
    // step * 2 <= 4 for the private selection query, so it takes no grind.
    let y = (0..k).map(|_| cur.sample(&mut b, 0)).collect::<Vec<_>>();
    let ee = b.eq_table(&y);
    let v = children.map(|x| b.dot(&x, &ee));
    let p = packed(&mut b, &[y, p].concat());
    let v = packed(&mut b, &v);
    let rem = b.base(encode(&remaining, |i| i.saturating_sub(k) as u64));
    let dim = b.base(encode(&it, |i| (i + k) as u64));
    let result = [vec![cur.at.clone()], p, v].concat();
    b.left
        .push(port(TREE, &[&[w[0].clone(), rem, dim], &result]));
    b.finish(None, result)
}
pub(super) struct Phases {
    #[cfg(feature = "prover")]
    plans: Vec<Kernel>,
    #[cfg(feature = "prover")]
    l: Layout,
}
impl Phases {
    pub fn build(p: &mut Assembly, l: Layout) -> Self {
        assert_eq!(p.len(), INIT);
        let mode = p.mode;
        let plans: Vec<_> = [
            init(mode, l),
            count(mode, l),
            row(mode),
            layer(mode, l, 1),
            layer(mode, l, 2),
            prod_round(mode, true),
            prod_round(mode, false),
        ]
        .into_iter()
        .map(|d| p.add(d))
        .collect();
        #[cfg(not(feature = "prover"))]
        let _ = plans;
        Self {
            #[cfg(feature = "prover")]
            plans,
            #[cfg(feature = "prover")]
            l,
        }
    }
}
#[cfg(feature = "prover")]
impl Phases {
    pub fn frames(
        &self,
        frames: &mut [Vec<Vec<u64>>],
        id: usize,
        node: &super::NodeProof,
        meta: &[crate::verifier::Component],
        t: &mut transcript::Tape,
    ) -> crate::Result<(Vec<u64>, [Vec<u64>; 5])> {
        use super::field::Request;
        use crate::{Error, Result, transcript::ZERO};
        let h = &node.header;
        let s = &node.statement;
        let child = id as u64;
        let y = h.instance_bits as u64;
        let k = s.counts[super::partition::PERM] as u64;
        let mut degrees = [s.read_once.len() as u64 + 1, 0];
        for (i, (c, &n)) in meta.iter().zip(&s.counts).enumerate() {
            let lr = c.slots.map(u64::from);
            let args = [
                child,
                i as u64,
                u64::from(n),
                y,
                lr[0],
                lr[1],
                degrees[0],
                degrees[1],
            ];
            let (f, _) = self.plans[1].run(&args, &[], |_, _| unreachable!())?;
            f.emit(COUNT, frames);
            for j in 0..2 {
                degrees[j] += lr[j] * u64::from(n);
            }
        }
        let args = [child, h.word_bits as u64, y, k];
        let advice = [s.public_input.clone(), degrees.to_vec()].concat();
        let mut samples = Vec::new();
        let (f, root) = self.plans[0].run_io(&args, &advice, |req| match req {
            Request::Event {
                current,
                observe,
                bits,
            } => {
                let r = t.event(current, observe, bits)?;
                if !observe {
                    samples.push(E::new(r[1], r[2]));
                }
                Ok(r)
            }
            Request::Call(_, _) => unreachable!(),
        })?;
        let receipts = self.plans[0].receipts(PARAMETERS, &f);
        let params = std::array::from_fn(|i| {
            receipts
                .iter()
                .filter(|v| v[1] == i as u64)
                .flat_map(|v| v[3..].iter().copied())
                .collect()
        });
        f.emit(INIT, frames);
        let beta = samples.pop().unwrap();
        let gamma = &samples[samples.len() - self.l.gamma..];
        let all = |a: &[E]| a.iter().flat_map(|e| [e.c0, e.c1]).collect::<Vec<_>>();
        let mut val = s
            .public_input
            .iter()
            .zip(&gamma[2..])
            .fold(beta, |a, (&w, &g)| a + g * E::new(w, 0))
            * E::new(root[1], root[2]);
        let coeff = all(&[vec![beta], gamma[..10].to_vec()].concat());
        for (i, words) in s.read_once.iter().enumerate() {
            let a = [
                vec![child, i as u64],
                words.clone(),
                coeff.clone(),
                all(&[val]),
            ]
            .concat();
            let (f, v) = self.plans[2].run(&a, &[], |_, _| unreachable!())?;
            f.emit(ROW, frames);
            val = E::new(v[0], v[1]);
        }
        if val != E::new(root[3], root[4]) {
            return Err(Error::Reduction("child public permutation boundary"));
        }
        let max = MAX_Y + self.l.z + self.l.slots - 1;
        let mut state = [vec![root[0]], all(&vec![ZERO; max]), root[1..].to_vec()].concat();
        let mut rem = y as usize + self.l.z + self.l.slots - 1;
        let mut dim = 0;
        while rem != 0 {
            let step = if rem % 2 == 1 { 1 } else { 2 };
            let args = [vec![child, rem as u64, dim as u64], state].concat();
            let mut solve = |req: Request<'_>| -> Result<Vec<u64>> {
                match req {
                    Request::Event {
                        current,
                        observe,
                        bits,
                    } => t.event(current, observe, bits),
                    Request::Call(id, w) => {
                        if !matches!(id, PRODUCT_ROUND | IDLE_ROUND) {
                            return Err(Error::Reduction("unexpected product-round call"));
                        }
                        let (f, v) = self.plans[id - INIT].run_io(w, &[], |r| match r {
                            Request::Event {
                                current,
                                observe,
                                bits,
                            } => t.event(current, observe, bits),
                            _ => unreachable!(),
                        })?;
                        f.emit(id, frames);
                        Ok(v)
                    }
                }
            };
            let (f, result) = self.plans[2 + step].run_io(&args, &[], &mut solve)?;
            f.emit(BINARY + step - 1, frames);
            state = result;
            dim += step;
            rem -= step;
        }
        Ok((state, params))
    }
}
