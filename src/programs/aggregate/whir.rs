//! The pinned rate-one WHIR ladder. Levels reuse the same two fold shapes,
//! query packets consume the donor's little-endian challenge bits, and each
//! authenticated row contributes both its corrected value and terminal weight.
#[cfg(feature = "prover")]
use super::field::Kernel;
use super::field::{Assembly, Backend, Definition};
use super::{
    closing,
    common::parameter,
    field::{Builder, Expr, encode, fields, packed, port, sum, table, wires},
    gate, merkle,
    transcript::{self, Cursor, UNUSED, masked},
};
use crate::{E, description::WordSource, transcript::ONE};
use WordSource::Constant as C;
mod query;

const ROOT: usize = closing::END;
const BASE: usize = ROOT + 1;
const EXT: usize = BASE + 1;
const SAMPLES: usize = EXT + 1;
const PACKET: usize = SAMPLES + 1;
const BATCH: usize = PACKET + 1;
#[cfg(feature = "prover")]
const FIRST_QUERY: usize = BATCH + 1;
const LEVEL: u64 = u64::from_le_bytes(*b"RCSwhirl");
const POS: u64 = u64::from_le_bytes(*b"RCSwhirp");
const INDEX: u64 = u64::from_le_bytes(*b"RCSwhiri");
const WALK: u64 = u64::from_le_bytes(*b"RCSwhirq");
const D: usize = leanvm_verifier::MAX_STACKED_LOG;
const MIN: usize = leanvm_verifier::MIN_STACKED_LOG;
const CTX: usize = 170;
// child,level,depth,mu,query count,last,is extension,block length,
// 6 (alpha,beta) pairs,32 low and 6 high coefficients,residual point,lambda.
fn send(b: &mut Builder, on: Expr, tag: u64, data: &[WordSource]) {
    let rec = masked(b, &on, tag, data);
    b.left.push(rec);
    b.right.push(vec![C(UNUSED)]);
}
fn receive(b: &mut Builder, tag: u64, data: &[WordSource]) {
    b.right.push(port(tag, &[data]));
    b.left.push(vec![C(UNUSED)]);
}
fn root(mode: Backend) -> Definition {
    let mut b = Builder::new(mode, 11, 0);
    let w = wires(0, 11);
    b.right.push(port(closing::PCS, &[&w]));
    let term = parameter(&mut b, &w[0], 6, D);
    let s = table(&mut b, &w[1], 5);
    for (j, v) in term.iter().enumerate() {
        let z = b.mul(sum(&s[..=j]), v.clone());
        b.zero(z);
    }
    let term = packed(&mut b, &term);
    send(
        &mut b,
        Expr::lit(ONE),
        LEVEL,
        &[
            w[..2].to_vec(),
            vec![C(0), w[6].clone()],
            w[2..6].to_vec(),
            w[7..].to_vec(),
            term,
        ]
        .concat(),
    );
    b.finish(None, vec![])
}
fn samples(mode: Backend) -> Definition {
    let mut b = Builder::new(mode, 5, 1);
    let w = wires(0, 5);
    let end = b.advice(1);
    b.left.push(port(POS, &[&w, &[C(0)]]));
    b.right.push(port(POS, &[&w[..4], &end, &w[3..4]]));
    b.finish(Some(SAMPLES), end)
}
fn depths() -> Vec<usize> {
    let mut range = vec![];
    for stack in MIN..=D {
        let c = leanvm_verifier::derive_config(stack, super::CHILD_LOG_INV_RATE).unwrap();
        let mut mu = stack;
        for (&f, &r) in c.folds.iter().zip(&c.log_inv_rates) {
            mu -= f;
            range.push(mu + r);
        }
    }
    range.sort_unstable();
    range.dedup();
    range
}
fn packet(mode: Backend) -> Definition {
    let mut b = Builder::new(mode, 7, 2);
    let w = wires(0, 7);
    b.right.push(port(POS, &[&w[..6]]));
    b.check_sum(&w[5], &w[6], &w[3]);
    b.nonzero(Expr::word(&w[6]));
    let ib = b.bits(&w[5], 8);
    let first = b.product(ib.into_iter().map(Expr::plus_one));
    let grind = b.base(first.scale(E::new(leanvm_verifier::QUERY_GRINDING_BITS.into(), 0)));
    let mut cur = Cursor {
        child: w[0].clone(),
        at: w[4].clone(),
    };
    let sample = cur.io(&mut b, Expr::lit(ONE), false, grind);
    let words = b.field(sample);
    let bits = words.iter().flat_map(|a| b.bits(a, 64)).collect::<Vec<_>>();
    let dep = table(&mut b, &w[2], 5);
    let rem = table(&mut b, &w[6], 8);
    let depths = depths();
    let mut idx = w[5].clone();
    for j in 0..128 / depths[0] {
        let valid = depths
            .iter()
            .copied()
            .filter(|d| (j + 1) * d <= 128)
            .collect::<Vec<_>>();
        let avail = sum(&valid.iter().map(|d| dep[*d].clone()).collect::<Vec<_>>());
        let live = b.mul(avail, sum(&rem[j + 1..]));
        let mut x = Expr::default();
        for d in valid {
            let chunk = encode(&bits[j * d..(j + 1) * d], |k| 1 << k);
            x = x.add(&b.mul(dep[d].clone(), chunk));
        }
        let x = b.base(x);
        send(
            &mut b,
            live.clone(),
            INDEX,
            &[w[0].clone(), w[1].clone(), idx.clone(), x],
        );
        let next = b.increment(&idx);
        let d = b.mul(live, Expr::word(&next).add(&Expr::word(&idx)));
        idx = b.base(Expr::word(&idx).add(&d));
    }
    b.left
        .push(port(POS, &[&w[..4], &[cur.at.clone(), idx.clone()]]));
    b.finish(None, vec![cur.at, idx])
}
fn batch(mode: Backend) -> Definition {
    let mut b = Builder::new(mode, CTX, 4);
    let w = wires(0, CTX);
    let final_state = b.advice(6);
    b.left.push(port(
        WALK,
        &[&w, &[C(0), C(1), C(0), C(0), C(0), C(0), C(0)]],
    ));
    b.right.push(port(WALK, &[&w, &w[4..5], &final_state]));
    b.finish(Some(BATCH), final_state[2..].to_vec())
}
struct Config {
    mu: Vec<Expr>,
    depth: WordSource,
    n: WordSource,
    block: WordSource,
    last: Expr,
    level: Vec<Expr>,
}
fn config(b: &mut Builder, stack: &WordSource, level: &WordSource, ext: bool) -> Config {
    let se = table(b, stack, 5);
    let le = table(b, level, 3);
    let mut mu = vec![Expr::default(); D + 1];
    let mut depth = Expr::default();
    let mut num = Expr::default();
    let mut block = Expr::default();
    let mut last = Expr::default();
    for s in MIN..=D {
        let c = leanvm_verifier::derive_config(s, super::CHILD_LOG_INV_RATE).unwrap();
        let mut left = s;
        for (i, &k) in c.folds.iter().enumerate() {
            left -= k;
            if (i != 0) != ext {
                continue;
            }
            let on = b.mul(se[s].clone(), le[i].clone());
            let d = left + c.log_inv_rates[i];
            mu[left] = mu[left].clone().add(&on);
            depth = depth.add(&on.clone().scale(E::new(d as u64, 0)));
            block = block.add(&on.clone().scale(E::new(1 << d, 0)));
            num = num.add(&on.clone().scale(E::new(c.queries[i] as u64, 0)));
            if i + 1 == c.folds.len() {
                last = last.add(&on);
            }
        }
    }
    b.zero(sum(&mu).plus_one());
    Config {
        mu,
        depth: b.base(depth),
        n: b.base(num),
        block: b.base(block),
        last,
        level: le,
    }
}
fn shifted(b: &mut Builder, le: &[Expr], p: &[Expr], j: usize, after: bool) -> Expr {
    le.iter().enumerate().fold(Expr::default(), |v, (i, on)| {
        let start = if after {
            6 + 4 * i
        } else if i == 0 {
            0
        } else {
            6 + 4 * (i - 1)
        };
        if start + j < p.len() {
            v.add(&b.mul(on.clone(), p[start + j].clone()))
        } else {
            v
        }
    })
}
fn level(mode: Backend, ext: bool) -> Definition {
    let n = 12 + 2 * D;
    let mut b = Builder::new(mode, n, 0);
    let w = wires(0, n);
    receive(&mut b, LEVEL, &w);
    b.left.push(port(
        merkle::AUTH,
        &[&w[..1], &w[2..3], &[C(1), C(0)], &w[4..8]],
    ));
    let shape = config(&mut b, &w[1], &w[2], ext);
    let k = if ext { 4 } else { 6 };
    let mut cur = Cursor {
        child: w[0].clone(),
        at: w[3].clone(),
    };
    let term = fields(&w[12..]);
    let mut claim = Expr::pair(&w[8..10]);
    let mut weight = Expr::pair(&w[10..12]);
    let mut ab = vec![];
    for j in 0..k {
        let row = (0..4).map(|_| cur.read(&mut b)).collect::<Vec<_>>();
        let alpha = cur.sample(&mut b, leanvm_verifier::FOLD_GRINDING_BITS);
        let beta = cur.sample(&mut b, 0);
        let expected = shifted(&mut b, &shape.level, &term, j, false);
        b.zero(expected.add(&alpha));
        let f = b
            .mul(alpha.clone(), row[1].clone())
            .add(&b.mul(beta.clone(), row[2].clone().add(&row[3])))
            .add(&row[0])
            .add(&claim);
        claim = row[0]
            .clone()
            .add(&b.mul(beta.clone(), row[2].clone()))
            .add(&b.mul(alpha.clone(), f));
        ab.extend([alpha, beta]);
    }
    ab.resize(12, Expr::default());
    let last = shape.last;
    let more = last.clone().plus_one();
    let nextroot = (0..2)
        .map(|_| cur.io(&mut b, more.clone(), true, C(0)))
        .collect::<Vec<_>>();
    let mut low = vec![];
    for j in 0usize..32 {
        let on = b.mul(
            last.clone(),
            sum(&shape.mu[usize::BITS as usize - j.leading_zeros() as usize..]),
        );
        low.push(cur.io(&mut b, on, true, C(0)));
    }
    let mut high = (0..k).map(|_| cur.read(&mut b)).collect::<Vec<_>>();
    high.resize(6, Expr::default());
    let mut suffix = vec![];
    let mut ood = vec![];
    for j in 0..D {
        let p = shifted(&mut b, &shape.level, &term, j, true);
        suffix.push(p);
        let on = b.mul(more.clone(), sum(&shape.mu[j + 1..]));
        ood.push(cur.io(
            &mut b,
            on,
            false,
            C(if j == 0 {
                leanvm_verifier::OOD_GRINDING_BITS.into()
            } else {
                0
            }),
        ));
    }
    let ov = cur.io(&mut b, more.clone(), true, C(0));
    let queries = b.call(
        C(SAMPLES as u64),
        vec![
            w[0].clone(),
            w[2].clone(),
            shape.depth.clone(),
            shape.n.clone(),
            cur.at,
        ],
        1,
    );
    cur.at = queries[0].clone();
    let lambda = cur.io(&mut b, more.clone(), false, C(0));
    let lw = b.base(last.clone());
    let muv = b.base(encode(&shape.mu, |i| i as u64));
    let data = packed(
        &mut b,
        &[ab, low.clone(), high, suffix.clone(), vec![lambda.clone()]].concat(),
    );
    let args = [
        vec![
            w[0].clone(),
            w[2].clone(),
            shape.depth,
            muv,
            shape.n,
            lw,
            C(u64::from(ext)),
            shape.block,
        ],
        data,
    ]
    .concat();
    assert_eq!(args.len(), CTX);
    let batch = fields(&b.call(C(BATCH as u64), args, 4));
    let l2 = b.mul(lambda.clone(), lambda.clone());
    claim = claim
        .add(&b.mul(lambda.clone(), ov))
        .add(&b.mul(l2.clone(), batch[0].clone()));
    let eq = b.eq(&ood, &suffix);
    weight = weight
        .add(&b.mul(lambda, eq))
        .add(&b.mul(l2, batch[1].clone()));
    let next = b.increment(&w[2]);
    let root = packed(&mut b, &nextroot);
    let values = packed(&mut b, &[claim.clone(), weight.clone()]);
    send(
        &mut b,
        more,
        LEVEL,
        &[
            w[..2].to_vec(),
            vec![next, cur.at.clone()],
            root,
            values,
            w[12..].to_vec(),
        ]
        .concat(),
    );
    let mut tail = vec![];
    for j in 0..5 {
        let on = b.mul(last.clone(), sum(&shape.mu[j + 1..]));
        let (next, r) = gate::poly2(&mut b, &mut cur, claim, on.clone());
        claim = next;
        let v = b.mul(on, r.clone().add(&suffix[j]));
        b.zero(v);
        tail.push(r);
    }
    let eq = b.eq_table(&tail);
    let final_open = b.dot(&low, &eq);
    let v = b.mul(weight, final_open).add(&claim);
    let v = b.mul(last.clone(), v);
    b.zero(v);
    send(&mut b, last, transcript::FINISH, &[w[0].clone(), cur.at]);
    b.finish(None, vec![])
}
pub(super) struct Opening {
    #[cfg(feature = "prover")]
    plans: Vec<Kernel>,
}
impl Opening {
    pub fn build(p: &mut Assembly) -> Self {
        assert_eq!(p.len(), ROOT);
        let mode = p.mode;
        let plans: Vec<_> = [
            root(mode),
            level(mode, false),
            level(mode, true),
            samples(mode),
            packet(mode),
            batch(mode),
        ]
        .into_iter()
        .chain(
            query::Kind::ALL
                .into_iter()
                .flat_map(|kind| [1, query::GROUP].map(|n| query::worker(mode, kind, n))),
        )
        .map(|d| p.add(d))
        .collect();
        #[cfg(not(feature = "prover"))]
        let _ = plans;
        Self {
            #[cfg(feature = "prover")]
            plans,
        }
    }
}
#[cfg(feature = "prover")]
impl Opening {
    fn samples(
        &self,
        out: &mut [Vec<Vec<u64>>],
        args: &[u64],
        t: &mut transcript::Tape,
    ) -> crate::Result<Vec<u64>> {
        use super::field::Request;
        let n = args[3];
        let mut i = 0;
        while i < n {
            let a = [args[..4].to_vec(), vec![t.at, i, n - i]].concat();
            let (f, res) = self.plans[PACKET - ROOT].run_io(&a, &[], |r| match r {
                Request::Event {
                    current,
                    observe,
                    bits,
                } => t.event(current, observe, bits),
                _ => unreachable!(),
            })?;
            i = res[1];
            f.emit(PACKET, out);
        }
        let (f, res) = self.plans[SAMPLES - ROOT].run(args, &[t.at], |_, _| unreachable!())?;
        f.emit(SAMPLES, out);
        Ok(res)
    }
    pub fn frames(
        &self,
        out: &mut [Vec<Vec<u64>>],
        child: &super::prove::ChildWitness,
        pcs: &[u64],
        term: &[u64],
        t: &mut transcript::Tape,
    ) -> crate::Result<()> {
        use super::field::Request;
        let levels = &child.trace.whir;
        let (f, _) = self.plans[0].run(pcs, term, |_, _| unreachable!())?;
        f.emit(ROOT, out);
        let mut args = [
            pcs[..2].to_vec(),
            vec![0, pcs[6]],
            pcs[2..6].to_vec(),
            pcs[7..].to_vec(),
            term.to_vec(),
        ]
        .concat();
        for (i, l) in levels.iter().enumerate() {
            let c = if i == 0 { BASE } else { EXT };
            let (f, _) = self.plans[c - ROOT].run_io(&args, &[], |r| match r {
                Request::Event {
                    current,
                    observe,
                    bits,
                } => t.event(current, observe, bits),
                Request::Call(gate::COORD, w) => child.app.gate.coordinate(out, w, t),
                Request::Call(SAMPLES, w) => self.samples(out, w, t),
                Request::Call(BATCH, w) => self.batch(out, &child.trace.read.openings[i], l, w),
                _ => unreachable!(),
            })?;
            if i + 1 < levels.len() {
                args = self.plans[c - ROOT]
                    .sent(LEVEL, &f)
                    .ok_or(crate::Error::Reduction("missing next WHIR level"))?;
            }
            f.emit(c, out);
        }
        Ok(())
    }
}
