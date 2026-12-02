//! Claims and public affine transposes between packed quadratic Boolean layers.

use crate::description::AffineBit;
use crate::{Component, Program};
use std::ops::{Add, AddAssign, Mul};

#[derive(Clone, Debug)]
pub struct BooleanClaim<F> {
    pub value: F,
    pub mu: [F; 16],
    pub point: Vec<F>,
    pub weights: Vec<Vec<F>>,
}

impl<F: Copy + Default> BooleanClaim<F> {
    pub fn empty(components: usize) -> Self {
        Self {
            value: F::default(),
            mu: [F::default(); 16],
            point: Vec::new(),
            weights: vec![Vec::new(); components],
        }
    }
}

pub fn input_width(component: &Component, layer: usize) -> usize {
    if layer >= component.layers.len() {
        0
    } else if layer == 0 {
        component.initial.len()
    } else {
        component.layers[layer - 1].left.len()
    }
}

pub fn needs_boundary_opening(program: &Program, counts: &[u32], height: usize) -> bool {
    program.components.iter().zip(counts).any(|(c, &n)| {
        if n == 0 || c.layers.len() != height {
            return false;
        }
        let width = c.layers.last().map_or(0, |layer| layer.left.len());
        c.residual
            .iter()
            .any(|row| row.terms.iter().any(|&j| j as usize >= width))
    })
}

// The donor's prefix-weight evaluator, with an arbitrary low sixteen-entry factor.
pub fn active_weight<F>(mu: &[F; 16], point: &[F], n: usize, one: F) -> F
where
    F: Copy + Default + Add<Output = F> + AddAssign + Mul<Output = F>,
{
    let (whole, tail) = (n / 16, n % 16);
    let prefix = if whole >= 1usize << point.len() {
        one
    } else {
        let (mut same, mut total) = (one, F::default());
        for (b, &r) in point.iter().enumerate().rev() {
            if whole >> b & 1 == 1 {
                total += same * (one + r);
                same = same * r;
            } else {
                same = same * (one + r);
            }
        }
        total
    };
    let sum = |values: &[F]| values.iter().fold(F::default(), |a, &b| a + b);
    let mut value = sum(mu) * prefix;
    if tail != 0 {
        let eq = point.iter().enumerate().fold(one, |a, (b, &r)| {
            a * if whole >> b & 1 == 1 { r } else { one + r }
        });
        value += eq * sum(&mu[..tail]);
    }
    value
}

// Flock's sparse row-fold transpose. Affine constants are accumulated separately.
pub(crate) fn pullback<F>(rows: &[AffineBit], weights: &[F], scale: F, out: &mut [F]) -> F
where
    F: Copy + Default + AddAssign + Mul<Output = F>,
{
    let mut constant = F::default();
    for (row, &weight) in rows.iter().zip(weights) {
        let weight = scale * weight;
        for &column in &row.terms {
            out[column as usize] += weight;
        }
        if row.constant {
            constant += weight;
        }
    }
    constant
}

// The same binary row-fold at unit scale needs only additions.
fn pullback_unscaled<F>(rows: &[AffineBit], weights: &[F], out: &mut [F]) -> F
where
    F: Copy + Default + AddAssign,
{
    let mut constant = F::default();
    for (row, &weight) in rows.iter().zip(weights) {
        for &column in &row.terms {
            out[column as usize] += weight;
        }
        if row.constant {
            constant += weight;
        }
    }
    constant
}

/// The three operand claims batched as A + beta B + beta^2 C.
#[allow(clippy::too_many_arguments)]
pub fn transpose<F>(
    program: &Program,
    counts: &[u32],
    layer: usize,
    wire: &[F],
    components: &[F],
    beta: F,
    mu: &[F; 16],
    point: &[F],
    one: F,
) -> (Vec<Vec<F>>, F)
where
    F: Copy + Default + Add<Output = F> + AddAssign + Mul<Output = F>,
{
    let _span = crate::verifier::profile::span!("Verify layer transpose");
    let mut constant = F::default();
    let rows = program
        .components
        .iter()
        .enumerate()
        .map(|(c, component)| {
            if counts[c] == 0 || layer >= component.layers.len() {
                return Vec::new();
            }
            let _span = crate::verifier::profile::span!("Verify layer component", component_id = c);
            let mut out = vec![F::default(); input_width(component, layer)];
            let mut affine = F::default();
            let matrix_span =
                crate::verifier::profile::span!("Verify declared layer matrix", component_id = c);
            let layer = &component.layers[layer];
            for (matrix, scale) in [
                (&layer.left, one),
                (&layer.right, beta),
                (&layer.add, beta * beta),
            ] {
                affine += pullback(matrix, wire, components[c] * scale, &mut out);
            }
            drop(matrix_span);
            let _span = crate::verifier::profile::span!("Verify layer suppression");
            constant += affine * active_weight(mu, point, counts[c] as usize, one);
            out
        })
        .collect();
    (rows, constant)
}

/// Introduce only the components whose native output is at `height`.
#[allow(clippy::too_many_arguments)]
pub fn residual_claim<F>(
    program: &Program,
    counts: &[u32],
    height: usize,
    wire: &[F],
    components: &[F],
    mu: &[F; 16],
    point: &[F],
    one: F,
) -> (BooleanClaim<F>, Option<BooleanClaim<F>>)
where
    F: Copy + Default + Add<Output = F> + AddAssign + Mul<Output = F>,
{
    let _span = crate::verifier::profile::span!("Verify residual transpose");
    let (mut state, mut witness, mut constant) = (Vec::new(), Vec::new(), F::default());
    for (c, component) in program.components.iter().enumerate() {
        if counts[c] == 0 || component.layers.len() != height {
            state.push(Vec::new());
            witness.push(Vec::new());
            continue;
        }
        let _span = crate::verifier::profile::span!("Verify output component", component_id = c);
        let width = component.layers.last().map_or(0, |layer| layer.left.len());
        let mut out = vec![F::default(); width + 64 * component.witness_words as usize];
        let affine = {
            let _span = crate::verifier::profile::span!("Verify residual matrix");
            pullback(&component.residual, wire, components[c], &mut out)
        };
        {
            let _span = crate::verifier::profile::span!("Verify residual suppression");
            constant += affine * active_weight(mu, point, counts[c] as usize, one);
        }
        witness.push(out.split_off(width));
        state.push(out);
    }
    let boundary = needs_boundary_opening(program, counts, height).then(|| BooleanClaim {
        value: F::default(),
        mu: *mu,
        point: point.to_vec(),
        weights: witness,
    });
    (
        BooleanClaim {
            value: constant,
            mu: *mu,
            point: point.to_vec(),
            weights: state,
        },
        boundary,
    )
}

/// Batch a newly introduced output claim with the existing operand claim.
/// The component supports are disjoint and share the current instance query.
pub fn activate<F>(claim: &mut BooleanClaim<F>, output: BooleanClaim<F>, scale: F)
where
    F: Copy + Default + AddAssign + Mul<Output = F>,
{
    claim.value += scale * output.value;
    for (old, mut new) in claim.weights.iter_mut().zip(output.weights) {
        if !new.is_empty() {
            debug_assert!(old.is_empty());
            for w in &mut new {
                *w = scale * *w;
            }
            *old = new;
        }
    }
}

/// Pull the first working-state claim back through its affine entry map.
pub fn initial_weights<F>(
    program: &Program,
    counts: &[u32],
    claim: &BooleanClaim<F>,
    one: F,
) -> (Vec<Vec<F>>, F)
where
    F: Copy + Default + Add<Output = F> + AddAssign + Mul<Output = F>,
{
    initial_weights_shared(program, counts, claim, one, None)
}

pub(crate) fn initial_weights_shared<F>(
    program: &Program,
    counts: &[u32],
    claim: &BooleanClaim<F>,
    one: F,
    shared: Option<&crate::gkr_layout::SharedKeccak>,
) -> (Vec<Vec<F>>, F)
where
    F: Copy + Default + Add<Output = F> + AddAssign + Mul<Output = F>,
{
    let _span = crate::verifier::profile::span!("Verify initial transpose");
    let mut constant = F::default();
    let weights = program
        .components
        .iter()
        .enumerate()
        .map(|(c, component)| {
            let mut out = vec![F::default(); 64 * component.witness_words as usize];
            let affine = {
                let _span = crate::verifier::profile::span!("Verify initial matrix");
                let source = if shared.is_some_and(|p| p.contains(c)) {
                    &claim.weights[shared.unwrap().first()]
                } else {
                    &claim.weights[c]
                };
                pullback_unscaled(&component.initial, source, &mut out)
            };
            {
                let _span = crate::verifier::profile::span!("Verify initial suppression");
                let factor = shared
                    .and_then(|p| {
                        p.members
                            .iter()
                            .find(|m| m.component == c)
                            .map(|m| p.active_member(m, &claim.mu, &claim.point, one))
                    })
                    .unwrap_or_else(|| {
                        active_weight(&claim.mu, &claim.point, counts[c] as usize, one)
                    });
                constant += affine * factor;
            }
            out
        })
        .collect();
    (weights, constant)
}
