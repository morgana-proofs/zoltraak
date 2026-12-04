//! Batched section-14 sumcheck. T stays sparse. Each claim weight is a
//! four-axis tensor product (three such products for the eight-channel
//! functional), so a round needs only its one-dimensional axis tables.
use super::*;
use crate::verifier::tensor::{Accumulator, TemplateClaim};
use std::collections::BTreeMap;
struct Term {
    scale: F128,
    axes: [Vec<F128>; 4],
}
impl Term {
    fn at(&self, mut index: u128) -> F128 {
        let mut v = self.scale;
        for t in &self.axes {
            v *= t[index as usize & (t.len() - 1)];
            index >>= t.len().ilog2();
        }
        v
    }
}
fn terms(p: &Program, old: &[Accumulator], fresh: &[TemplateClaim], sc: &[F128]) -> Vec<Term> {
    let mut out = vec![];
    for (q, &scale) in old.iter().zip(sc) {
        let (o, q) = q.point.split_at(3);
        let (a, q) = q.split_at(p.output_bits as usize);
        let (u, z) = q.split_at(1 + p.input_bits as usize);
        out.push(Term {
            scale,
            axes: [o, a, u, z].map(|a| eq_table(&native_point(a))),
        });
    }
    for (q, &scale) in fresh.iter().zip(&sc[old.len()..]) {
        let source = eq_table(&native_point(&q.u));
        let z = eq_table(&native_point(&q.z0))
            .into_iter()
            .zip(eq_table(&native_point(&q.z)))
            .map(|(a, b)| a * b)
            .collect::<Vec<_>>();
        let stride = 1 << p.words();
        let slots_used = 1 << p.slots();
        let slots = eq_table(&native_point(&q.operands.slot));
        let tuple = (0..1 << p.output_bits)
            .map(|i| {
                if i / stride >= slots_used {
                    F128::ZERO
                } else {
                    q.operands
                        .gamma
                        .get(i % stride)
                        .copied()
                        .map(native)
                        .unwrap_or(F128::ZERO)
                        * slots[i / stride]
                }
            })
            .collect();
        for (channels, rows) in [
            (0..3, eq_table(&native_point(&q.operands.native))),
            (3..6, eq_table(&native_point(&q.operands.boolean))),
            (6..8, tuple),
        ] {
            let mut ops = vec![F128::ZERO; 8];
            for i in channels {
                ops[i] = native(q.operands.scales[i]);
            }
            out.push(Term {
                scale,
                axes: [ops, rows, source.clone(), z.clone()],
            });
        }
    }
    out
}
impl Verifier {
    pub fn prove_fold(&self, inherited: &[Accumulator], fresh: &[TemplateClaim]) -> Result<Proof> {
        let p = self.program();
        let mut ps = ProverState::new(self.id.words(), self.fold_digest(inherited, fresh)?.words());
        let mut terms = terms(
            p,
            inherited,
            fresh,
            &ps.sample_vec(inherited.len() + fresh.len()),
        );
        let mut init = BTreeMap::new();
        for e in self.entries() {
            let source = e.column.map_or(1, |x| 2 * u128::from(x));
            let z = e.component as u128;
            let index =
                ((((z << (1 + p.input_bits)) | source) << p.output_bits | u128::from(e.row)) << 3)
                    | e.channel as u128;
            *init.entry(index).or_insert(F128::ZERO) += native(e.value());
        }
        let mut t: Vec<_> = init.into_iter().collect();
        for (axis, bits) in [3, p.output_bits as usize, 1 + p.input_bits as usize, p.z()]
            .into_iter()
            .enumerate()
        {
            for _ in 0..bits {
                let mut it = t.iter().copied().peekable();
                let mut pairs = vec![];
                let mut msg = [F128::ZERO; 3];
                while let Some((i, v)) = it.next() {
                    let j = i >> 1;
                    let mut pair = [F128::ZERO; 2];
                    pair[i as usize & 1] = v;
                    if it.peek().is_some_and(|(k, _)| *k >> 1 == j) {
                        pair[1] = it.next().unwrap().1;
                    }
                    let weight = |b| terms.iter().map(|term| term.at((j << 1) | b)).sum::<F128>();
                    let h0 = weight(0);
                    let dh = h0 + weight(1);
                    let dv = pair[0] + pair[1];
                    msg[0] += h0 * pair[0];
                    msg[2] += dh * dv;
                    pairs.push((j, pair[0], dv));
                }
                ps.add_round_poly(&msg, false);
                let r = ps.sample();
                t = pairs.into_iter().map(|(i, v, d)| (i, v + r * d)).collect();
                for term in &mut terms {
                    poly::fold(&mut term.axes[axis], r);
                }
            }
        }
        ps.add_scalar(t.first().map_or(F128::ZERO, |v| v.1));
        Ok(ps.into_proof())
    }
}
