//! Portable oracle verifier for the experimental reduction; no prover kernels.

use crate::{State, instance_vars, protocol};
use verifier::multilinear::{eq_kernel, poly_eval};
use verifier::transcript::Transcript;
use verifier::{Digest, E, Proof};

const ZERO: E = E::new(0, 0);
const ONE: E = E::new(1, 0);
type Result<T> = std::result::Result<T, String>;
fn error(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}
fn check(ok: bool, name: &str) -> Result<()> {
    if ok { Ok(()) } else { Err(name.into()) }
}

pub fn output_claim(tr: &mut Transcript, outputs: &[State]) -> Result<donor::OutputClaim> {
    let log = instance_vars(outputs.len());
    tr.grind_check(verifier::grinding_bits(log as u128))
        .map_err(error)?;
    let point = tr.samples(log);
    let weights = eq_kernel(&point);
    let pad = ONE + E::sum(weights[..outputs.len()].iter().copied());
    let actual = tr.next_scalars(25).map_err(error)?;
    let zero = protocol::zero_output();
    for lane in 0..25 {
        let expected = E::sum(
            outputs
                .iter()
                .zip(&weights)
                .map(|(state, &w)| w * E::new(state[lane], 0)),
        ) + pad * E::new(zero[lane], 0);
        check(expected == actual[lane], "public output oracle")?;
    }
    Ok(donor::OutputClaim {
        instance: point.into_iter().map(crate::native_scalar).collect(),
        lanes: std::array::from_fn(|j| crate::native_scalar(actual[j])),
    })
}

struct Claim {
    value: E,
    mu: [E; 16],
    point: Vec<E>,
}

fn prefix(point: &[E], n: usize) -> E {
    if n >= 1usize << point.len() {
        return ONE;
    }
    let (mut same, mut total) = (ONE, ZERO);
    for (b, &r) in point.iter().enumerate().rev() {
        if n >> b & 1 != 0 {
            total += same * (ONE + r);
            same *= r;
        } else {
            same *= ONE + r;
        }
    }
    total
}

fn mu_at(s: E) -> [E; 16] {
    let mut powers = [ONE; 24];
    for j in 1..24 {
        powers[j] = powers[j - 1] * s;
    }
    verifier::keccak::RMFE_EMBED
        .map(|e| E::sum((0..24).filter(|b| e >> b & 1 != 0).map(|b| powers[b])))
}

fn iota(mu: &[E; 16], point: &[E], n: usize, round: usize) -> E {
    let head = eq_kernel(&point[..7]);
    E::sum(
        (0..64)
            .filter(|j| keccak256::RC[round] >> j & 1 != 0)
            .map(|j| mu[j % 16] * head[j / 16]),
    ) * prefix(&point[7..], n)
}

pub fn flat(inputs: &[State], outputs: &[State], proof: &Proof) -> Result<()> {
    check(
        !inputs.is_empty() && inputs.len() == outputs.len(),
        "fixture shape",
    )?;
    let n = inputs.len();
    let statement = protocol::fixture_digest(inputs, outputs);
    let mut tr = Transcript::new(
        proof,
        Digest(keccak256::hash(protocol::FLAT_LABEL)),
        statement,
        true,
    );
    let output = output_claim(&mut tr, outputs)?;
    tr.grind_check(verifier::grinding_bits(5)).map_err(error)?;
    let lanes = tr.samples(5);
    let weights = eq_kernel(&lanes);
    let instance = output
        .instance
        .into_iter()
        .map(crate::scalar)
        .collect::<Vec<_>>();
    let pad = ONE + prefix(&instance, n);
    let zero = protocol::zero_output();
    let value = E::sum(
        (0..25).map(|j| weights[j] * (crate::scalar(output.lanes[j]) + pad * E::new(zero[j], 0))),
    );
    let constants = [E::new(1 << 16, 0), E::new(1 << 32, 0)];
    let scale = (ONE + constants[0]) * (ONE + constants[1]);
    let mut point = constants.map(|x| x * (ONE + x).inv()).to_vec();
    point.extend(lanes);
    point.extend(instance);
    let mut claim = Claim {
        value: value * scale.inv(),
        mu: std::array::from_fn(|i| E::new(1 << i, 0)),
        point,
    };
    for round in (0..24).rev() {
        let product = tr.next_scalars(47).map_err(error)?;
        let projected = E::sum((0..47).map(|k| {
            product[k]
                * E::sum(
                    (0..16)
                        .filter(|&a| verifier::keccak::RMFE_PROJECT[a] >> k & 1 != 0)
                        .map(|a| claim.mu[a]),
                )
        }));
        check(
            projected + iota(&claim.mu, &claim.point, n, round) == claim.value,
            "flat RMFE projection",
        )?;
        tr.grind_check(verifier::grinding_bits(46)).map_err(error)?;
        let s = tr.sample();
        let mu = mu_at(s);
        let kappa = E::sum(mu);
        let mut value = poly_eval(&product, s);
        let mut point = Vec::with_capacity(claim.point.len());
        for &old in &claim.point {
            let coefficients = tr.sumcheck_round_poly(3, value, Some(old)).map_err(error)?;
            let r = tr.sample();
            value = poly_eval(&coefficients, r);
            point.push(r);
        }
        let values = tr.next_scalars(3).map_err(error)?;
        check(
            value == kappa * values[0] + (kappa + values[1]) * values[2],
            "flat nonlinear terminal",
        )?;
        tr.grind_check(verifier::grinding_bits(2)).map_err(error)?;
        let beta = tr.sample();
        let mut value = values[0] + beta * values[1] + beta * beta * values[2];
        let head = eq_kernel(&point[..7]);
        let mut weights = vec![ZERO; 1600];
        for j in 0..1600 {
            let w = mu[j % 16] * head[j / 16];
            weights[j] += w;
            weights[verifier::keccak::along(j, 1)] += beta * w;
            weights[verifier::keccak::along(j, 2)] += beta * beta * w;
        }
        let weights = verifier::keccak::linear_transpose(&weights);
        let mut position = Vec::with_capacity(11);
        for _ in 0..11 {
            let coefficients = tr.sumcheck_round_poly(3, value, None).map_err(error)?;
            let r = tr.sample();
            value = poly_eval(&coefficients, r);
            position.push(r);
        }
        let state = tr.next_scalar().map_err(error)?;
        let eq = eq_kernel(&position);
        let weight = E::sum(weights.iter().zip(&eq).map(|(&w, &e)| w * e));
        check(value == weight * state, "flat linear terminal")?;
        let mu = eq_kernel(&position[..4]).try_into().unwrap();
        let mut next = position[4..].to_vec();
        next.extend(&point[7..]);
        claim = Claim {
            value: state,
            mu,
            point: next,
        };
    }
    let head = eq_kernel(&claim.point[..7]);
    let instance = eq_kernel(&claim.point[7..]);
    let expected = E::sum(inputs.iter().zip(instance).map(|(state, scale)| {
        let mut inner = ZERO;
        for (lane, &word) in state.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let z = bits.trailing_zeros() as usize;
                let j = 64 * lane + z;
                inner += claim.mu[j % 16] * head[j / 16];
                bits &= bits - 1;
            }
        }
        scale * inner
    }));
    check(expected == claim.value, "flat input oracle")?;
    tr.finish().map_err(error)
}

/// Independent bit-position reference, used only by the oracle verifier/tests.
pub fn advance_rounds(state: &mut State, first: usize, count: usize) {
    for round in first..first + count {
        let bits = (0..1600)
            .map(|j| state[j / 64] >> (j % 64) & 1 != 0)
            .collect::<Vec<_>>();
        let mut u = vec![false; 1600];
        keccak256::positions::linear(&bits, &mut u, |a, b| a ^ b);
        state.fill(0);
        for j in 0..1600 {
            let value = u[j]
                ^ (!u[verifier::keccak::along(j, 1)] & u[verifier::keccak::along(j, 2)])
                ^ (j < 64 && keccak256::RC[round] >> j & 1 != 0);
            state[j / 64] |= (value as u64) << (j % 64);
        }
    }
}
