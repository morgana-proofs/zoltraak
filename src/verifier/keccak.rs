//! Two twelve-round traces per ordinary Keccak-f call. The low pack bit
//! selects the trace. The midpoint is the first trace's output and the
//! second trace's input, at the same address in the committed bit view.
use super::Verification;
use std::ops::ControlFlow::Continue;
use super::{
    protocol::{Scalar, Transcript},
    round_matrix::{Projections, WireWeight},
    shape::{Channel, Entry, Shape, log},
    tiling::LocalPoint,
};
use crate::{
    E,
    programs::keccak::HALF_ROUNDS,
    transcript::grinding_bits,
    verifier::{
        rmfe::{self, active_weight},
        sumcheck,
    },
};

/// The instance-pack variables precede the local wire and component variables.
#[derive(Clone, Copy)]
pub(super) enum LayerAxis {
    Pack(usize),
    Local,
}

pub(super) const BITS: usize = 1600;
pub(super) const MIDDLE: usize = 0;
pub(super) const INPUT: usize = 1 << 11;
pub(super) const OUTPUT: usize = 1 << 12;
pub(super) const STATES: [usize; 3] = [OUTPUT, INPUT, MIDDLE];

/// Keccak contributes only its normal call port to the program tensor.
pub(super) fn fixed_entries(id: usize) -> Vec<Entry> {
    let mut entries = Vec::with_capacity(1 + 2 * BITS);
    if id != 0 {
        entries.push(Entry {
            channel: Channel::Right,
            row: 1,
            column: None,
            component: id as u32,
            coefficient: [id as u64, 0],
        });
    }
    for (first, start) in [(2, INPUT), (27, OUTPUT)] {
        for j in 0..BITS {
            entries.push(Entry {
                channel: Channel::Right,
                row: (first + j / 64) as u32,
                column: Some((start + j) as u32),
                component: id as u32,
                coefficient: [1 << (j % 64), 0],
            });
        }
    }
    entries
}

pub(super) type Opening<F = E> = (LocalPoint<F>, F);
#[derive(Clone)]
pub(super) struct RoundClaim<F, Weights = Vec<F>> {
    pub value: F,
    pub mu: [F; 16],
    pub point: Vec<F>,
    pub weights: Weights,
}
pub(super) struct Prefix<F = E> {
    pub output: Opening<F>,
    pub claim: RoundClaim<F, WireWeight<F>>,
}
pub(super) fn challenge<T: Transcript>(
    t: &mut T,
    _: LayerAxis,
    value: T::F,
    equality: Option<T::F>,
) -> Verification<(T::F, T::F)> {
    let poly = t.sumcheck_round_poly(if equality.is_some() { 3 } else { 4 }, value, equality)?;
    let r = t.sample();
    Continue((r, T::F::poly_eval(&poly, r)))
}
pub(super) fn state_point<F: Scalar>(
    s: &Shape,
    y: &[F],
    wire: &[F],
    segment: F,
    end: bool,
) -> LocalPoint<F> {
    let (component, _) = s.keccak.unwrap();
    let mut a = wire.to_vec();
    // The end selects midpoint/output. The start selects input/midpoint.
    a.extend(if end {
        [F::ZERO, segment]
    } else {
        [F::ONE + segment, F::ZERO]
    });
    a.resize(s.x(), F::ZERO);
    let mut y = y.to_vec();
    y.resize(s.y(), F::ZERO);
    let z = (0..s.z())
        .map(|i| {
            if component >> i & 1 == 1 {
                F::ONE
            } else {
                F::ZERO
            }
        })
        .collect();
    LocalPoint { a, y, z }
}

/// The fixed five-lane chi check from LeanVM. Iota is public and applies
/// only to the live calls, using the constant of the selected half.
fn round<T: Transcript>(
    t: &mut T,
    count: usize,
    depth: usize,
    claim: RoundClaim<T::F, WireWeight<T::F>>,
    projections: &mut Projections<T>,
    mut draw: impl FnMut(&mut T, LayerAxis, T::F, Option<T::F>) -> Verification<(T::F, T::F)>,
) -> Verification<RoundClaim<T::F, WireWeight<T::F>>> {
    let coeff = t.next_scalars(leanvm_verifier::keccak::PRODUCT_BITS)?;
    let h = claim.point[0];
    let active = active_weight(&claim.mu, &claim.point[1..], count);
    t.check_equal(
        T::F::dot(&rmfe::projection_weights(&claim.mu), &coeff)
            + claim.weights.iota(depth, h) * active,
        claim.value,
        "Keccak chi projection",
    )?;
    let nonce_at = projections.trace.as_ref().map(|rec| rec.position(t));
    t.grind_check(grinding_bits(rmfe::PROJECTION_DEGREE))?;
    let s = t.sample();
    let mu = rmfe::embedding_weights(s);
    let kappa = mu.into_iter().sum::<T::F>();
    let mut value = T::F::poly_eval(&coeff, s);
    let mut point = Vec::with_capacity(claim.point.len());
    let mut pack_messages = Vec::new();
    let mut wire_messages = Vec::new();
    for (i, &eq) in claim.point.iter().enumerate() {
        let (r, next) = draw(t, LayerAxis::Pack(i), value, Some(eq))?;
        if let Some(rec) = &projections.trace {
            let stream = rec.scalars;
            let end = rec.position(t);
            pack_messages.push([stream[end - 2], stream[end - 1], r]);
        }
        point.push(r);
        value = next;
    }
    let mut local = Vec::with_capacity(11);
    for _ in 0..11 {
        let (r, next) = draw(t, LayerAxis::Local, value, None)?;
        if let Some(rec) = &projections.trace {
            let stream = rec.scalars;
            let end = rec.position(t);
            wire_messages.push([stream[end - 3], stream[end - 2], stream[end - 1], r]);
        }
        local.push(r);
        value = next;
    }
    let [u, v, w] = [t.next_scalar()?, t.next_scalar()?, t.next_scalar()?];
    let weight = projections.project(&claim.weights, &local)?;
    t.check_equal(
        value,
        weight * (kappa * u + (kappa + v) * w),
        "Keccak chi terminal",
    )?;
    t.grind_check(grinding_bits(2))?;
    let beta = t.sample();
    if let (Some(rec), Some(nonce_at)) = (&mut projections.trace, nonce_at) {
        rec.output.rounds.push(super::trace::ChiTrace {
            count,
            value: claim.value,
            mu: claim.mu,
            pack: claim.point,
            old_wire: claim.weights.output,
            old_beta: claim.weights.beta,
            coeff,
            xi: s,
            nonce: rec.scalars[nonce_at],
            pack_messages,
            wire_messages,
            operands: [u, v, w],
            projection: weight,
            beta,
        });
    }
    Continue(RoundClaim {
        value: u + beta * (v + beta * w),
        mu,
        point,
        weights: WireWeight {
            output: local.try_into().expect("eleven wire coordinates"),
            beta: Some(beta),
        },
    })
}
#[cfg_attr(
    feature = "profile-verifier",
    tracing::instrument(name = "Verify Keccak prefix", skip_all)
)]
pub(super) fn read<T: Transcript>(
    t: &mut T,
    s: &Shape,
    projections: &mut Projections<T>,
) -> Verification<Option<Prefix<T::F>>> {
    let Some((_, n)) = s.keccak else {
        return Continue(None);
    };
    let y = log(n as u64);
    let q = super::query(t, y + 1 + 11)?;
    let (instance, rest) = q.split_at(y);
    let (segment, wire) = (rest[0], &rest[1..]);
    let output = (
        state_point(s, instance, wire, segment, true),
        t.next_scalar()?,
    );
    let (lo, hi) = instance.split_at(y.min(4));
    let mut mu = [T::F::ZERO; 16];
    mu[..1 << lo.len()].copy_from_slice(&T::F::eq_kernel(lo));
    let mut claim = RoundClaim {
        value: output.1,
        mu,
        point: [vec![segment], hi.to_vec()].concat(),
        weights: WireWeight {
            output: wire.try_into().expect("eleven wire coordinates"),
            beta: None,
        },
    };
    for depth in (1..HALF_ROUNDS).rev() {
        claim = round(t, n, depth, claim, projections, challenge)?;
    }
    Continue(Some(Prefix { output, claim }))
}

/// The base round contributes its packed polynomial messages to the common
/// challenge schedule. Its transpose leaves a claim directly on input/midpoint.
pub(super) fn base<T: Transcript>(
    t: &mut T,
    s: &Shape,
    prefix: Prefix<T::F>,
    projections: &mut Projections<T>,
    challenge: impl FnMut(&mut T, LayerAxis, T::F, Option<T::F>) -> Verification<(T::F, T::F)>,
) -> Verification<[Opening<T::F>; 2]> {
    let (_, n) = s.keccak.unwrap();
    let claim = round(t, n, 0, prefix.claim, projections, challenge)?;
    let low = log(n as u64).min(4);
    let stream_begin = projections.trace.as_ref().map(|rec| rec.position(t));
    let check = sumcheck::verify(t, claim.value, low + 11, 2)?;
    let (lo, wire) = check.point.split_at(low);
    let value = t.next_scalar()?;
    let weight = T::F::multilinear_eval(&claim.mu[..1 << low], lo)
        * projections.project(&claim.weights, wire)?;
    t.check_equal(check.value, weight * value, "Keccak input and midpoint")?;
    if let (Some(rec), Some(stream_begin)) = (&mut projections.trace, stream_begin) {
        let stream = rec.scalars;
        rec.output.endpoint = Some(super::trace::EndpointTrace {
            value: claim.value,
            mu: claim.mu,
            pack: claim.point.clone(),
            wire: claim.weights.output,
            beta: claim.weights.beta.expect("final round beta"),
            messages: check
                .point
                .iter()
                .enumerate()
                .map(|(i, &r)| {
                    [
                        stream[stream_begin + 2 * i],
                        stream[stream_begin + 2 * i + 1],
                        r,
                    ]
                })
                .collect(),
            opening: value,
        });
    }
    let y = [lo, &claim.point[1..]].concat();
    Continue([
        prefix.output,
        (state_point(s, &y, wire, claim.point[0], false), value),
    ])
}
