//! A single bit-domain tiling sumcheck and ringswitch for the compact witness.
#[cfg(feature = "prover")]
use super::field::Kernel;
use super::field::{Assembly, Backend, Definition};
use super::{
    common::{parameter, publish},
    field::{Builder, Expr, encode, fields, packed, port, sum, table, wires},
    fold::Layout,
    gate, keccak, partition, sponge, tiling,
    transcript::Cursor,
};
use crate::{E, description::WordSource, transcript::ONE};
use WordSource::Constant as C;
const ROOT: usize = gate::END;
const PSI: usize = ROOT + 1;
const MAP: usize = PSI + 1;
pub(super) const END: usize = MAP + 1;
pub(super) const PCS: u64 = u64::from_le_bytes(*b"RCSpcs01");
const D: usize = leanvm_verifier::MAX_STACKED_LOG;
const Y: usize = 24;
fn square(b: &mut Builder, x: Expr) -> Expr {
    b.mul(x.clone(), x)
}
fn psi(mode: Backend) -> Definition {
    let mut b = Builder::new(mode, 18, 2);
    let w = wires(0, 18);
    let v = fields(&w);
    let mut x = v[0].clone();
    let mut out = Expr::default();
    for g in &v[1..] {
        out = out.add(&b.mul(g.clone(), x.clone()));
        x = square(&mut b, x);
    }
    let out = b.field(out);
    b.finish(Some(PSI), out)
}
fn map(mode: Backend) -> Definition {
    // Eight consecutive terms of the Frobenius expansion, for four
    // coordinates. This component is reused by every block of coordinates.
    const N: usize = 4;
    let mut b = Builder::new(mode, 4 * N, 2 * (N + 8));
    let w = wires(0, 4 * N);
    let v = fields(&w);
    let mut r = v[..N].to_vec();
    let mut terms = vec![];
    for _ in 0..8 {
        terms.push(
            b.product(
                r.iter()
                    .zip(&v[N..])
                    .map(|(a, c)| a.clone().plus_one().add(c)),
            ),
        );
        for a in &mut r {
            *a = square(&mut b, a.clone());
        }
    }
    let out = packed(&mut b, &[r, terms].concat());
    b.finish(Some(MAP), out)
}
fn point(b: &mut Builder, id: &WordSource, q: usize, axes: [&[Expr]; 4]) {
    for (i, v) in axes.iter().enumerate() {
        let raw = packed(b, v);
        b.left.push(port(
            tiling::POINT,
            &[&[id.clone(), C(q as u64), C(i as u64)], &raw],
        ));
    }
}
fn close(mode: Backend, l: Layout) -> Definition {
    let mut b = Builder::new(mode, 5, 0);
    let w = wires(0, 5);
    let id = &w[0];
    b.right.push(port(gate::CLOSE, &[&w]));
    let logical = parameter(&mut b, id, 5, l.x + Y + l.z + 1);
    let (a, rest) = logical.split_at(l.x);
    let (y, rest) = rest.split_at(Y);
    let (z, target) = rest.split_at(l.z);
    let p = target[0].clone();
    let oo = b.advice(2 * (Y + 1 + 11 + 1));
    b.right
        .push(port(sponge::OUTPUT, &[&[id.clone(), w[3].clone()], &oo]));
    let oo = fields(&oo);
    let seg = oo[Y].clone();
    let mut end_a = oo[Y + 1..Y + 12].to_vec();
    end_a.extend([Expr::default(), seg]);
    end_a.resize(l.x, Expr::default());
    let ii = b.advice(2 * (4 + 1 + Y - 4 + 11 + 1));
    b.right
        .push(port(keccak::ENDPOINT, &[&[id.clone(), w[3].clone()], &ii]));
    let ii = fields(&ii);
    let mut start_y = ii[..4].to_vec();
    start_y.extend_from_slice(&ii[5..Y + 1]);
    let mut start_a = ii[Y + 1..Y + 12].to_vec();
    start_a.extend([ii[4].clone().plus_one(), Expr::default()]);
    start_a.resize(l.x, Expr::default());
    let kz = (0..l.z)
        .map(|j| Expr::lit(E::new(((partition::PERM >> j) & 1) as u64, 0)))
        .collect::<Vec<_>>();
    let eval = fields(&b.advice(8));
    for (i, v) in eval.iter().enumerate() {
        let val = b.field(v.clone());
        b.right
            .push(port(tiling::RESULT, &[&[id.clone(), C(i as u64)], &val]));
    }
    let dd = table(&mut b, &w[1], 5);
    let mut cur = Cursor {
        child: id.clone(),
        at: w[4].clone(),
    };
    let extra = [cur.sample(&mut b, 0), cur.sample(&mut b, 0)];
    let mut bits = vec![];
    let mut value = p;
    for (i, k) in [oo.last().unwrap(), ii.last().unwrap()]
        .into_iter()
        .enumerate()
    {
        value = value.add(&b.mul(extra[i].clone(), k.clone()));
    }
    for j in 0..D + 6 {
        let live = if j < 6 {
            Expr::lit(ONE)
        } else {
            sum(&dd[j - 5..])
        };
        let (next, r) = gate::poly2(&mut b, &mut cur, value, live);
        bits.push(r);
        value = next;
    }
    let bit_v = cur.read(&mut b);
    let basis = b.product(bits[..6].iter().enumerate().map(|(i, r)| {
        r.clone()
            .scale(E::new(crate::verifier::basis_power(i) ^ 1, 0))
            .plus_one()
    }));
    let word = b.mul(eval[0].clone(), basis);
    let weight = b.dot(&extra, &eval[2..]).add(&eval[1]).add(&word);
    let t = b.mul(weight, bit_v.clone());
    b.zero(t.add(&value));
    let mut ws = bits[6..].to_vec();
    ws.resize(D + 6, Expr::default());
    point(&mut b, id, 0, [a, y, z, &ws]);
    point(&mut b, id, 1, [a, y, z, &bits]);
    point(&mut b, id, 2, [&end_a, &oo[..Y], &kz, &bits]);
    point(&mut b, id, 3, [&start_a, &start_y, &kz, &bits]);
    let slices = (0..64).map(|_| cur.read(&mut b)).collect::<Vec<_>>();
    let lo = b.eq_table(&bits[..6]);
    let v = b.dot(&lo, &slices);
    b.zero(v.add(&bit_v));
    let mut fg = vec![cur.sample(&mut b, leanvm_verifier::BATCH_GRINDING_BITS)];
    fg.extend((1..16).map(|_| cur.sample(&mut b, 0)));
    let lambda = cur.sample(&mut b, 0);
    let f = &fg[..8];
    let g = &fg[8..];
    let gw = packed(&mut b, g);
    let psi = slices
        .iter()
        .map(|s| {
            let x = b.field(s.clone());
            Expr::pair(&b.call(C(PSI as u64), [x, gw.clone()].concat(), 2))
        })
        .collect::<Vec<_>>();
    let mut ring = Expr::default();
    let mut basis = E::new(2, 0);
    for p in (0..8).rev() {
        for _ in 0..8 {
            basis = basis.square();
        }
        let mut v = keccak::poly(&mut b, &psi, &Expr::lit(basis));
        for _ in 0..8 * p {
            v = square(&mut b, v);
        }
        ring = ring.add(&b.mul(f[p].clone(), v));
    }
    let ood = b.advice(4 + 2 * D + 2);
    let min = leanvm_verifier::MIN_STACKED_LOG;
    let stack = b.base(encode(&dd, |s| s.max(min) as u64));
    b.right
        .push(port(sponge::OOD, &[&[id.clone(), stack.clone()], &ood]));
    let oodpoint = fields(&ood[4..ood.len() - 2]);
    let oodv = Expr::pair(&ood[ood.len() - 2..]);
    let term = fields(&b.advice(2 * D));
    publish(&mut b, id, 6, &term, true);
    // Rotate the six original lane variables to the end of the PCS point.
    let se = table(&mut b, &stack, 5);
    let mut prime = vec![];
    for j in 0..D {
        let mut v = Expr::default();
        for d in min..=D {
            if j < d {
                let k = (j + 6) % d;
                v = v.add(&b.mul(se[d].clone(), term[k].clone()));
            }
        }
        prime.push(v);
    }
    let eqood = b.eq(&prime, &oodpoint);
    let mut pad = vec![];
    let mut on = vec![];
    for (j, coord) in prime.iter().enumerate() {
        let active = sum(&dd[j + 1..]);
        let selected = b.mul(active, coord.clone());
        pad.push(coord.clone().add(&selected).plus_one());
        on.push(selected);
    }
    let pad = b.product(pad);
    let mut fr = bits[6..].to_vec();
    fr.resize(D.next_multiple_of(4), Expr::default());
    on.resize(fr.len(), Expr::default());
    let mut gr = g.to_vec();
    let mut wt = Expr::default();
    for fp in f {
        let mut factors = vec![Expr::lit(ONE); 8];
        for (r, t) in fr.chunks_exact_mut(4).zip(on.chunks_exact(4)) {
            let inputs = packed(&mut b, &[r.to_vec(), t.to_vec()].concat());
            let all = fields(&b.call(C(MAP as u64), inputs, 24));
            r.clone_from_slice(&all[..4]);
            for (i, x) in all[4..].iter().enumerate() {
                factors[i] = b.mul(factors[i].clone(), x.clone());
            }
        }
        let group = b.dot(&gr, &factors);
        wt = wt.add(&b.mul(fp.clone(), group));
        for x in &mut gr {
            for _ in 0..8 {
                *x = square(&mut b, x.clone());
            }
        }
    }
    let target = ring.add(&b.mul(lambda.clone(), oodv));
    let top = b.mul(pad, wt).add(&b.mul(lambda, eqood));
    let val = packed(&mut b, &[target, top]);
    b.left.push(port(
        PCS,
        &[&[id.clone(), stack], &ood[..4], &[cur.at], &val],
    ));
    b.finish(None, vec![])
}
pub(super) struct Closing {
    #[cfg(feature = "prover")]
    plans: [Kernel; 3],
}
impl Closing {
    pub fn build(p: &mut Assembly, l: Layout) -> Self {
        assert_eq!(p.len(), ROOT);
        let mode = p.mode;
        let root = p.add(close(mode, l));
        let psi = p.add(psi(mode));
        let map = p.add(map(mode));
        #[cfg(not(feature = "prover"))]
        let _ = (root, psi, map);
        Self {
            #[cfg(feature = "prover")]
            plans: [root, psi, map],
        }
    }
    #[cfg(feature = "prover")]
    pub fn frames(
        &self,
        out: &mut [Vec<Vec<u64>>],
        child: &super::prove::ChildWitness,
        logical: &[u64],
        ood: &[u64],
        t: &mut super::transcript::Tape,
    ) -> crate::Result<(Vec<u64>, Vec<u64>)> {
        use super::field::Request;
        use crate::transcript::ZERO;
        let (id, node, trace) = (child.ordinal, child.node, child.trace);
        let a = [
            id as u64,
            node.header.word_bits as u64,
            node.header.instance_bits as u64,
            trace.rounds[0].count as u64,
            t.at,
        ];
        let mut advice = logical.to_vec();
        let words = |v: &[E]| v.iter().flat_map(|e| [e.c0, e.c1]).collect::<Vec<_>>();
        for i in 2..4 {
            let axes = &trace.tiling[i].axes;
            let mut y = axes[1].clone();
            y.resize(Y, ZERO);
            let wire = &axes[0][..11];
            if i == 2 {
                advice.extend(words(
                    &[
                        y,
                        vec![axes[0][12]],
                        wire.to_vec(),
                        vec![trace.rounds[0].value],
                    ]
                    .concat(),
                ));
            } else {
                advice.extend(words(
                    &[
                        y[..4].to_vec(),
                        vec![ONE + axes[0][11]],
                        y[4..].to_vec(),
                        wire.to_vec(),
                        vec![trace.endpoint.as_ref().unwrap().opening],
                    ]
                    .concat(),
                ));
            }
        }
        for v in &trace.tiling {
            advice.extend([v.value.c0, v.value.c1]);
        }
        advice.extend(&ood[2..]);
        let mut term = trace
            .whir
            .iter()
            .flat_map(|level| {
                level
                    .rounds
                    .iter()
                    .map(|ab| ab[0])
                    .chain(level.tail.iter().copied())
            })
            .collect::<Vec<_>>();
        term.resize(D, ZERO);
        let term = words(&term);
        advice.extend(&term);
        let (f, _) = self.plans[0].run_io(&a, &advice, |req| match req {
            Request::Event {
                current,
                observe,
                bits,
            } => t.event(current, observe, bits),
            Request::Call(gate::COORD, w) => child.app.gate.coordinate(out, w, t),
            Request::Call(c, w) => {
                let (f, v) = self.plans[c - ROOT].run(w, &[], |_, _| unreachable!())?;
                f.emit(c, out);
                Ok(v)
            }
        })?;
        let pcs = self.plans[0].receipts(PCS, &f).pop().unwrap();
        f.emit(ROOT, out);
        Ok((pcs, term))
    }
}
