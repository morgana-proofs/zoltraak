//! LeanVM's packed three-operand reduction for A*B+C, with affine entry/exit claims.

use super::sumcheck;
use crate::boolean::{
    BooleanClaim, initial_weights, needs_boundary_opening, residual_weights, transpose,
};
use crate::claims::SliceClaim;
use crate::description::Layout;
use crate::error::require;
use crate::transcript::{ONE, ProofTranscript, ZERO, dot, eq_kernel, grinding_bits, poly_eval};
use crate::{E, Program, Result, Statement};
use leanvm_verifier::keccak::{EMBED_BITS, PRODUCT_BITS, RMFE_EMBED, RMFE_PROJECT};

pub fn instance_vars(layout: &Layout) -> usize {
    layout.y.max(9)
}

pub fn projection_weights(mu: &[E; 16]) -> Vec<E> {
    (0..PRODUCT_BITS)
        .map(|bit| {
            E::sum(
                (0..16)
                    .filter(|&i| RMFE_PROJECT[i] >> bit & 1 == 1)
                    .map(|i| mu[i]),
            )
        })
        .collect()
}

pub fn embedding_weights(s: E) -> [E; 16] {
    let mut powers = [ONE; EMBED_BITS];
    for i in 1..EMBED_BITS {
        powers[i] = powers[i - 1] * s;
    }
    std::array::from_fn(|i| {
        E::sum(
            (0..EMBED_BITS)
                .filter(|b| RMFE_EMBED[i] >> b & 1 == 1)
                .map(|b| powers[b]),
        )
    })
}

pub struct LayerReduction {
    pub mu: [E; 16],
    pub point: Vec<E>,
    pub local: Vec<E>,
    pub values: [E; 3],
}

pub fn verify_layer(
    transcript: &mut ProofTranscript,
    claim: &BooleanClaim<E>,
    layout: &Layout,
) -> Result<LayerReduction> {
    let product = transcript.next_scalars(PRODUCT_BITS)?;
    require(
        dot(&projection_weights(&claim.mu), &product) == claim.value,
        "RMFE projection",
    )?;
    transcript.grind_check(grinding_bits((PRODUCT_BITS - 1) as u128))?;
    let s = transcript.sample();
    let mut value = poly_eval(&product, s);
    let mut point = Vec::with_capacity(claim.point.len());
    // The equality factor stays outside each pack round, as in the donor.
    for &equality in &claim.point {
        let coefficients = transcript.sumcheck_round_poly(3, value, Some(equality))?;
        let r = transcript.sample();
        point.push(r);
        value = poly_eval(&coefficients, r);
    }
    let terminal = sumcheck::verify(transcript, value, layout.x + layout.z, 3)?;
    let values = [
        transcript.next_scalar()?,
        transcript.next_scalar()?,
        transcript.next_scalar()?,
    ];
    let wire = eq_kernel(&terminal.point[..layout.x]);
    let components = eq_kernel(&terminal.point[layout.x..]);
    let weight = E::sum(
        claim
            .weights
            .iter()
            .enumerate()
            .map(|(c, weights)| components[c] * dot(&wire[..weights.len()], weights)),
    );
    require(
        terminal.value
            == weight * (values[0] * values[1] + E::sum(embedding_weights(s)) * values[2]),
        "Boolean quadratic",
    )?;
    Ok(LayerReduction {
        mu: embedding_weights(s),
        point,
        local: terminal.point,
        values,
    })
}

pub fn verify(
    transcript: &mut ProofTranscript,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
) -> Result<Vec<SliceClaim>> {
    let y = instance_vars(layout);
    transcript.grind_check(grinding_bits((layout.x + y + layout.z) as u128))?;
    let instance = transcript.samples(y);
    let local = transcript.samples(layout.x + layout.z);
    let wire = eq_kernel(&local[..layout.x]);
    let components = eq_kernel(&local[layout.x..]);
    let mu = eq_kernel(&instance[..4]).try_into().unwrap();
    let point = instance[4..].to_vec();
    let (weights, boundary_weights, constant) = residual_weights(
        program,
        &statement.counts,
        &wire,
        &components,
        &mu,
        &point,
        ONE,
    );
    let boundary = needs_boundary_opening(program).then(|| BooleanClaim {
        value: ZERO,
        mu,
        point: point.clone(),
        weights: boundary_weights,
    });
    let boundary = match boundary {
        Some(mut claim) => {
            claim.value = transcript.next_scalar()?;
            Some(claim)
        }
        None => None,
    };
    let mut claim = BooleanClaim {
        value: boundary.as_ref().map_or(ZERO, |c| c.value) + constant,
        mu,
        point,
        weights,
    };
    for layer in (0..layout.depth).rev() {
        let reduced = verify_layer(transcript, &claim, layout)?;
        transcript.grind_check(grinding_bits(2))?;
        let beta = transcript.sample();
        let wire = eq_kernel(&reduced.local[..layout.x]);
        let components = eq_kernel(&reduced.local[layout.x..]);
        let (weights, constant) = transpose(
            program,
            &statement.counts,
            layer,
            &wire,
            &components,
            beta,
            &reduced.mu,
            &reduced.point,
            ONE,
        );
        claim = BooleanClaim {
            value: reduced.values[0]
                + beta * (reduced.values[1] + beta * reduced.values[2])
                + constant,
            mu: reduced.mu,
            point: reduced.point,
            weights,
        };
    }
    let (weights, constant) = initial_weights(program, &statement.counts, &claim, ONE);
    claim.weights = weights;
    claim.value += constant;
    let mut openings = vec![verify_input(transcript, &claim, layout)?];
    if let Some(boundary) = boundary {
        openings.push(verify_input(transcript, &boundary, layout)?);
    }
    Ok(openings)
}

fn verify_input(
    transcript: &mut ProofTranscript,
    claim: &BooleanClaim<E>,
    layout: &Layout,
) -> Result<SliceClaim> {
    let low = sumcheck::verify(transcript, claim.value, 4, 2)?;
    let mu = dot(&eq_kernel(&low.point), &claim.mu);
    let word_vars = layout.x - 6;
    let terminal = sumcheck::verify(transcript, low.value, word_vars + layout.z, 2)?;
    let values: [E; 64] = transcript.next_scalars(64)?.try_into().unwrap();
    let words = eq_kernel(&terminal.point[..word_vars]);
    let components = eq_kernel(&terminal.point[word_vars..]);
    let weights: [E; 64] = std::array::from_fn(|z| {
        E::sum(claim.weights.iter().enumerate().map(|(c, weights)| {
            components[c]
                * E::sum(
                    weights
                        .chunks(64)
                        .enumerate()
                        .map(|(slot, w)| words[slot] * w.get(z).copied().unwrap_or(ZERO)),
                )
        }))
    });
    require(
        terminal.value == mu * dot(&values, &weights),
        "Boolean input opening",
    )?;
    let point = [
        &terminal.point[..word_vars],
        &low.point,
        &claim.point,
        &terminal.point[word_vars..],
    ]
    .concat();
    Ok(SliceClaim { point, values })
}
