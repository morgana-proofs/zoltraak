//! One native 512-wide Keccak cache. Every pair of sixteen-instance packs
//! contains the two halves of the same sixteen calls, with their own iotas.
use super::*;
use crate::{programs::keccak::HALF_ROUNDS, verifier::keccak::LayerAxis};
use keccak::RoundClaim;
pub(super) struct Prefix {
    circuit: chi::Cache,
    scratch: chi::Scratch,
    claim: RoundClaim<F128>,
    output: keccak::Opening,
}
pub(super) fn challenge(
    ps: &mut ProverState,
    _: LayerAxis,
    coeff: &[F128],
    normalized: bool,
) -> F128 {
    ps.add_round_poly(coeff, normalized);
    ps.sample()
}
impl Prefix {
    fn round(
        &mut self,
        ps: &mut ProverState,
        depth: usize,
        draw: impl FnMut(&mut ProverState, LayerAxis, &[F128], bool) -> F128,
    ) {
        self.claim = chi::prove_layer(
            ps,
            &self.circuit,
            &mut self.scratch,
            depth,
            &self.claim,
            draw,
        );
    }
    pub(super) fn base(
        mut self,
        ps: &mut ProverState,
        s: &Shape,
        challenge: impl FnMut(&mut ProverState, LayerAxis, &[F128], bool) -> F128,
    ) -> [keccak::Opening; 2] {
        let (_, n) = s.keccak.unwrap();
        self.round(ps, 0, challenge);
        let low = shape::log(n as u64).min(4);
        let lanes = 1 << low;
        let rows = chi::at_packs(&self.circuit, &self.claim.point);
        let mut state = vec![F128::ZERO; (1 << 11) * lanes];
        let mut weights = vec![F128::ZERO; state.len()];
        for ((dst, ws), (row, &weight)) in state
            .chunks_exact_mut(lanes)
            .zip(weights.chunks_exact_mut(lanes))
            .zip(rows.iter().zip(&self.claim.weights))
        {
            dst.copy_from_slice(&row[..lanes]);
            for (w, &m) in ws.iter_mut().zip(&self.claim.mu) {
                *w = weight * m;
            }
        }
        let (point, _, value) = poly::product(ps, weights, state);
        ps.add_scalar(value);
        let (lo, wire) = point.split_at(low);
        let y = [lo, &self.claim.point[1..]].concat();
        [
            self.output,
            (
                keccak::state_point(
                    s,
                    &scalars(&y),
                    &scalars(wire),
                    scalar(self.claim.point[0]),
                    false,
                ),
                scalar(value),
            ),
        ]
    }
}

pub(super) fn prove(ps: &mut ProverState, s: &Shape, parts: &[Part]) -> Option<Prefix> {
    let (k, n) = s.keccak?;
    let y = shape::log(n as u64);
    let q = query(ps, y + 1 + 11);
    let (instance, rest) = q.split_at(y);
    let (h, wire) = (rest[0], &rest[1..]);
    let mut weights = eq_table(wire);
    weights.truncate(keccak::BITS);
    let instance_maps = tables::InstanceProjection::new(instance);
    let [mid, end] = [keccak::MIDDLE, keccak::OUTPUT].map(|off| {
        poly::dot(
            &weights,
            &parts[k].bit_projections(off, keccak::BITS, &instance_maps),
        )
    });
    let value = mid + h * (mid + end);
    ps.add_scalar(value);
    let output = keccak::state_point(s, &scalars(instance), &scalars(wire), scalar(h), true);
    let (lo, hi) = instance.split_at(y.min(4));
    let mut mu = [F128::ZERO; 16];
    mu[..1 << lo.len()].copy_from_slice(&eq_table(lo));
    let circuit = chi::Cache::new(&parts[k]);
    let scratch = chi::Scratch::new(circuit.written());
    let mut prefix = Prefix {
        circuit,
        scratch,
        claim: RoundClaim {
            mu,
            point: [vec![h], hi.to_vec()].concat(),
            weights,
            value,
        },
        output: (output, scalar(value)),
    };
    for depth in (1..HALF_ROUNDS).rev() {
        prefix.round(ps, depth, challenge);
    }
    Some(prefix)
}
