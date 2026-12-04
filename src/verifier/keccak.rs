//! Two twelve-round traces per ordinary Keccak-f call. The low pack bit
//! selects the trace. The midpoint is the first trace's output and the
//! second trace's input, at the same address in the committed bit view.
use super::{
    shape::{Channel, Entry, Shape, log},
    tiling::LocalPoint,
};
use crate::{
    E, Result,
    error::require,
    programs::keccak::HALF_ROUNDS,
    transcript::{ONE, ProofTranscript, ZERO, eq_kernel, grinding_bits, multilinear_eval},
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

pub(super) type Opening = (LocalPoint, E);
#[derive(Clone)]
pub(super) struct RoundClaim<F> {
    pub value: F,
    pub mu: [F; 16],
    pub point: Vec<F>,
    pub weights: Vec<F>,
}
pub(super) struct Prefix {
    pub output: Opening,
    pub claim: RoundClaim<E>,
}
pub(super) fn challenge(
    t: &mut ProofTranscript,
    _: LayerAxis,
    value: E,
    equality: Option<E>,
) -> Result<(E, E)> {
    let poly = t.sumcheck_round_poly(if equality.is_some() { 3 } else { 4 }, value, equality)?;
    let r = t.sample();
    Ok((r, crate::transcript::poly_eval(&poly, r)))
}
pub(super) fn state_point(s: &Shape, y: &[E], wire: &[E], segment: E, end: bool) -> LocalPoint {
    let (component, _) = s.keccak.unwrap();
    let mut a = wire.to_vec();
    // The end selects midpoint/output. The start selects input/midpoint.
    a.extend(if end {
        [ZERO, segment]
    } else {
        [ONE + segment, ZERO]
    });
    a.resize(s.x(), ZERO);
    let mut y = y.to_vec();
    y.resize(s.y(), ZERO);
    let z = (0..s.z())
        .map(|i| if component >> i & 1 == 1 { ONE } else { ZERO })
        .collect();
    LocalPoint { a, y, z }
}

/// The fixed five-lane chi check from LeanVM. Iota is public and applies
/// only to the live calls, using the constant of the selected half.
fn round(
    t: &mut ProofTranscript,
    count: usize,
    depth: usize,
    claim: RoundClaim<E>,
    mut draw: impl FnMut(&mut ProofTranscript, LayerAxis, E, Option<E>) -> Result<(E, E)>,
) -> Result<RoundClaim<E>> {
    let coeff = t.next_scalars(leanvm_verifier::keccak::PRODUCT_BITS)?;
    let h = claim.point[0];
    let [lo, hi] = [depth, depth + HALF_ROUNDS].map(|r| {
        E::sum(
            (0..64)
                .filter(|j| (keccak256::RC[r] >> j) & 1 != 0)
                .map(|j| claim.weights[j]),
        )
    });
    let active = active_weight(&claim.mu, &claim.point[1..], count);
    require(
        crate::transcript::dot(&rmfe::projection_weights(&claim.mu), &coeff)
            + (lo + h * (lo + hi)) * active
            == claim.value,
        "Keccak chi projection",
    )?;
    t.grind_check(grinding_bits(rmfe::PROJECTION_DEGREE))?;
    let s = t.sample();
    let mu = rmfe::embedding_weights(s);
    let kappa = E::sum(mu);
    let mut value = crate::transcript::poly_eval(&coeff, s);
    let mut point = Vec::with_capacity(claim.point.len());
    for (i, &eq) in claim.point.iter().enumerate() {
        let (r, next) = draw(t, LayerAxis::Pack(i), value, Some(eq))?;
        point.push(r);
        value = next;
    }
    let mut local = Vec::with_capacity(11);
    for _ in 0..11 {
        let (r, next) = draw(t, LayerAxis::Local, value, None)?;
        local.push(r);
        value = next;
    }
    let [u, v, w] = [t.next_scalar()?, t.next_scalar()?, t.next_scalar()?];
    let weight = wire_dot(&local, &claim.weights);
    require(
        value == weight * (kappa * u + (kappa + v) * w),
        "Keccak chi terminal",
    )?;
    t.grind_check(grinding_bits(2))?;
    let beta = t.sample();
    let (bits, lanes) = (eq_kernel(&local[..6]), eq_kernel(&local[6..]));
    let lane_weights: [E; 25] = std::array::from_fn(|l| {
        let shift = |i| lanes[leanvm_verifier::keccak::along(l * 64, i) / 64];
        lanes[l] + beta * (shift(4) + beta * shift(3))
    });
    let weights = (0..BITS)
        .map(|j| lane_weights[j / 64] * bits[j % 64])
        .collect::<Vec<_>>();
    Ok(RoundClaim {
        value: u + beta * (v + beta * w),
        mu,
        point,
        weights: leanvm_verifier::keccak::linear_transpose(&weights),
    })
}
#[cfg_attr(
    feature = "profile-verifier",
    tracing::instrument(name = "Verify Keccak prefix", skip_all)
)]
pub(super) fn read(t: &mut ProofTranscript, s: &Shape) -> Result<Option<Prefix>> {
    let Some((_, n)) = s.keccak else {
        return Ok(None);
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
    let mut mu = [ZERO; 16];
    mu[..1 << lo.len()].copy_from_slice(&eq_kernel(lo));
    let mut claim = RoundClaim {
        value: output.1,
        mu,
        point: [vec![segment], hi.to_vec()].concat(),
        weights: eq_kernel(wire)[..BITS].to_vec(),
    };
    for depth in (1..HALF_ROUNDS).rev() {
        claim = round(t, n, depth, claim, challenge)?;
    }
    Ok(Some(Prefix { output, claim }))
}

/// The base round contributes its packed polynomial messages to the common
/// challenge schedule. Its transpose leaves a claim directly on input/midpoint.
pub(super) fn base(
    t: &mut ProofTranscript,
    s: &Shape,
    prefix: Prefix,
    challenge: impl FnMut(&mut ProofTranscript, LayerAxis, E, Option<E>) -> Result<(E, E)>,
) -> Result<[Opening; 2]> {
    let (_, n) = s.keccak.unwrap();
    let claim = round(t, n, 0, prefix.claim, challenge)?;
    let low = log(n as u64).min(4);
    let check = sumcheck::verify(t, claim.value, low + 11, 2)?;
    let (lo, wire) = check.point.split_at(low);
    let value = t.next_scalar()?;
    let weight = multilinear_eval(&claim.mu[..1 << low], lo)? * wire_dot(wire, &claim.weights);
    require(check.value == weight * value, "Keccak input and midpoint")?;
    let y = [lo, &claim.point[1..]].concat();
    Ok([
        prefix.output,
        (state_point(s, &y, wire, claim.point[0], false), value),
    ])
}

/// Factor a wire equality into bit and lane weights at a single query point.
fn wire_dot(point: &[E], weights: &[E]) -> E {
    let (bit, lane) = point.split_at(6);
    let bits = eq_kernel(bit);
    let lanes = eq_kernel(lane);
    E::sum(
        weights
            .chunks(64)
            .zip(lanes)
            .map(|(row, lane)| lane * crate::transcript::dot(&bits[..row.len()], row)),
    )
}
