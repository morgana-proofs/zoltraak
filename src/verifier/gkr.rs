//! LeanVM's packed three-operand reduction for A*B+C, with affine entry/exit claims.

use super::coefficients::PreparedBoundaryMaps;
use super::matrices::{WireWeights, transpose};
use super::multiclaim::OpeningClaim;
use super::sumcheck;
use crate::boolean::{BooleanClaim, activate};
use crate::claims::SliceClaim;
use crate::description::Layout;
use crate::error::require;
use crate::gkr_layout::{GkrLayer, OutputGroup};
use crate::transcript::{ONE, ProofTranscript, ZERO, dot, eq_kernel, grinding_bits, poly_eval};
use crate::{E, Program, Result, Statement};
use leanvm_verifier::keccak::{EMBED_BITS, PRODUCT_BITS, RMFE_EMBED, RMFE_PROJECT};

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
    pub values: [E; 3],
    pub(crate) wire: WireWeights,
    pub components: Vec<E>,
}

/// At a native-output boundary, the same embedding point also tests a new
/// residual polynomial of degree at most EMBED_BITS-1. Account for both tests.
pub fn projection_degree(introduce_output: bool) -> u128 {
    (PRODUCT_BITS - 1 + usize::from(introduce_output) * (EMBED_BITS - 1)) as u128
}

pub fn verify_layer(
    transcript: &mut ProofTranscript,
    claim: &BooleanClaim<E>,
    shape: &GkrLayer,
    introduce_output: bool,
) -> Result<LayerReduction> {
    let _span = super::profile::span!("Verify quadratic layer");
    let rmfe = super::profile::span!("Verify RMFE projection");
    let product = transcript.next_scalars(PRODUCT_BITS)?;
    require(
        dot(&projection_weights(&claim.mu), &product) == claim.value,
        "RMFE projection",
    )?;
    transcript.grind_check(grinding_bits(projection_degree(introduce_output)))?;
    let s = transcript.sample();
    let mut value = poly_eval(&product, s);
    drop(rmfe);
    let rounds = super::profile::span!("Verify quadratic sumchecks");
    let mut point = Vec::with_capacity(claim.point.len());
    // The equality factor stays outside each pack round, as in the donor.
    for &equality in &claim.point {
        let coefficients = transcript.sumcheck_round_poly(3, value, Some(equality))?;
        let r = transcript.sample();
        point.push(r);
        value = poly_eval(&coefficients, r);
    }
    let terminal = sumcheck::verify(transcript, value, shape.x + shape.z, 3)?;
    let values = [
        transcript.next_scalar()?,
        transcript.next_scalar()?,
        transcript.next_scalar()?,
    ];
    drop(rounds);
    let equality = super::profile::span!("Verify quadratic equality tables");
    let wire = WireWeights::new(&terminal.point[..shape.x]);
    let components = shape.scatter(&eq_kernel(&terminal.point[shape.x..]), claim.weights.len());
    drop(equality);
    let weights = super::profile::span!("Verify quadratic weight evaluation");
    let weight = E::sum(
        shape
            .components
            .iter()
            .map(|&c| components[c] * wire.dot(&claim.weights[c])),
    );
    require(
        terminal.value
            == weight * (values[0] * values[1] + E::sum(embedding_weights(s)) * values[2]),
        "Boolean quadratic",
    )?;
    drop(weights);
    Ok(LayerReduction {
        mu: embedding_weights(s),
        point,
        values,
        wire,
        components,
    })
}

fn output_query(
    transcript: &mut ProofTranscript,
    group: &OutputGroup,
    coordinates: usize,
    initial: bool,
    components: usize,
) -> Result<(Vec<E>, WireWeights, Vec<E>)> {
    let _query = super::profile::span!("Verify output query");
    let variables = coordinates + group.x + group.z;
    // An empty query has no random verifier message. The donor also treats
    // zero-bit grinding as a no-op, with no nonce or permutation.
    if variables != 0 {
        let degree = if initial {
            variables as u128
        } else {
            group.degree(coordinates)
        };
        transcript.grind_check(grinding_bits(degree))?;
    }
    let instance = transcript.samples(coordinates);
    let wire_point = transcript.samples(group.x);
    let component_point = transcript.samples(group.z);
    let _tables = super::profile::span!("Verify output equality tables");
    let wire = WireWeights::new(&wire_point);
    let weights = group.scatter(&eq_kernel(&component_point), components);
    Ok((instance, wire, weights))
}

fn bind_output<'a>(
    transcript: &mut ProofTranscript,
    outputs: (BooleanClaim<E>, Option<OpeningClaim<'a>>),
) -> Result<(BooleanClaim<E>, Option<OpeningClaim<'a>>)> {
    let (mut claim, boundary) = outputs;
    let boundary = if let Some(mut boundary) = boundary {
        boundary.value = transcript.next_scalar()?;
        claim.value += boundary.value;
        Some(boundary)
    } else {
        None
    };
    Ok((claim, boundary))
}

pub(crate) fn join_shared(
    transcript: &mut ProofTranscript,
    shared: &crate::gkr_layout::SharedKeccak,
    mut claim: BooleanClaim<E>,
    scales: &[E],
    weights: Vec<E>,
) -> Result<BooleanClaim<E>> {
    let _span = super::profile::span!("Verify shared Keccak join");
    let terminal = sumcheck::verify(transcript, claim.value, shared.variables(), 2)?;
    let value = transcript.next_scalar()?;
    let weight = shared.join_weight(&claim.point, scales, &terminal.point, ONE);
    require(terminal.value == weight * value, "shared Keccak join")?;
    claim.value = value;
    claim.point = terminal.point;
    claim.weights = vec![Vec::new(); claim.weights.len()];
    claim.weights[shared.first()] = weights;
    Ok(claim)
}

pub fn reduce<'a>(
    transcript: &mut ProofTranscript,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    boundary_maps: &'a PreparedBoundaryMaps,
) -> Result<Vec<OpeningClaim<'a>>> {
    let _span = super::profile::span!("Verify Boolean GKR");
    let shared = if let Some(shared) = &layout.gkr.shared_keccak {
        let mode = transcript.next_scalar()?;
        require(mode == ZERO || mode == ONE, "shared Keccak mode")?;
        (mode == ONE).then_some(shared)
    } else {
        None
    };
    let layers = shared.map_or(layout.gkr.layers.as_slice(), |p| p.layers.as_slice());
    let depth = layout.gkr.layers.len();
    if depth == 0 {
        return Ok(vec![boundary_maps.initial(
            BooleanClaim::empty(program.components.len()),
            &statement.counts,
        )]);
    }
    let y = layout.gkr.layers[depth - 1].y;
    let (instance, wire, components) = output_query(
        transcript,
        layout.gkr.outputs[depth].as_ref().unwrap(),
        y,
        true,
        program.components.len(),
    )?;
    let head = y.min(4);
    let mut mu = eq_kernel(&instance[..head]);
    mu.resize(16, ZERO);
    let mu = mu.try_into().unwrap();
    let point = instance[head..].to_vec();
    let (mut claim, boundary) = bind_output(
        transcript,
        boundary_maps.output(&statement.counts, depth, &wire, &components, &mu, &point),
    )?;
    let mut boundaries = boundary.into_iter().collect::<Vec<_>>();
    for (layer, shape) in layers.iter().enumerate().rev() {
        let group = layout.gkr.outputs[layer].as_ref();
        let introduce = group.is_some();
        let mut reduced = verify_layer(transcript, &claim, shape, introduce)?;
        // Bind a committed-output value before the fresh batching challenge.
        let output = if let Some(group) = group {
            let tail = layers[layer - 1].y.saturating_sub(4);
            let extra = tail - reduced.point.len();
            let (coordinates, wire, components) =
                output_query(transcript, group, extra, false, program.components.len())?;
            let scale = coordinates.iter().fold(ONE, |v, &r| v * (ONE + r));
            for value in &mut reduced.values {
                *value *= scale;
            }
            reduced.point.extend(coordinates);
            let (output, boundary) = bind_output(
                transcript,
                boundary_maps.output(
                    &statement.counts,
                    layer,
                    &wire,
                    &components,
                    &reduced.mu,
                    &reduced.point,
                ),
            )?;
            boundaries.extend(boundary);
            Some(output)
        } else {
            None
        };
        transcript.grind_check(grinding_bits(if introduce { 3 } else { 2 }))?;
        let beta = transcript.sample();
        let (weights, constant) = transpose(
            program,
            &statement.counts,
            layout,
            layer,
            &reduced.wire,
            &reduced.components,
            beta,
            &reduced.mu,
            &reduced.point,
            shared.filter(|p| p.pooled_layer(layer)),
        );
        claim = BooleanClaim {
            value: reduced.values[0]
                + beta * (reduced.values[1] + beta * reduced.values[2])
                + constant,
            mu: reduced.mu,
            point: reduced.point,
            weights,
        };
        if let Some(output) = output {
            activate(&mut claim, output, beta * beta * beta);
        }
        if let Some(shared) = shared.filter(|p| layer + 1 == p.depth) {
            claim = join_shared(
                transcript,
                shared,
                claim,
                &reduced.components,
                reduced.wire.keccak_transpose(ONE, beta, layer).0,
            )?;
        }
    }
    let mut openings = vec![boundary_maps.initial_shared(claim, &statement.counts, shared)];
    openings.extend(boundaries);
    Ok(openings)
}

pub fn verify(
    transcript: &mut ProofTranscript,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    boundary_maps: &PreparedBoundaryMaps,
) -> Result<SliceClaim> {
    let claims = reduce(transcript, program, statement, layout, boundary_maps)?;
    super::multiclaim::reduce(transcript, &claims, layout)
}
