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

pub fn input_width(component: &Component, layer: usize) -> usize {
    if layer == 0 {
        component.initial.len()
    } else {
        component.layers[(layer - 1).min(component.layers.len() - 1)]
            .left
            .len()
    }
}

pub fn needs_boundary_opening(program: &Program) -> bool {
    program.components.iter().any(|c| {
        let width = c.layers.last().unwrap().left.len();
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
fn pullback<F>(rows: &[AffineBit], weights: &[F], scale: F, out: &mut [F]) -> F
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
    let mut constant = F::default();
    let rows = program
        .components
        .iter()
        .enumerate()
        .map(|(c, component)| {
            let mut out = vec![F::default(); input_width(component, layer)];
            let mut affine = F::default();
            if layer < component.layers.len() {
                let layer = &component.layers[layer];
                for (matrix, scale) in [
                    (&layer.left, one),
                    (&layer.right, beta),
                    (&layer.add, beta * beta),
                ] {
                    affine += pullback(matrix, wire, components[c] * scale, &mut out);
                }
            } else {
                for (r, value) in out.iter_mut().enumerate() {
                    *value = components[c] * beta * beta * wire[r];
                }
            }
            constant += affine * active_weight(mu, point, counts[c] as usize, one);
            out
        })
        .collect();
    (rows, constant)
}

/// Pull zero residuals back to the final state and the original committed witness.
#[allow(clippy::too_many_arguments)]
pub fn residual_weights<F>(
    program: &Program,
    counts: &[u32],
    wire: &[F],
    components: &[F],
    mu: &[F; 16],
    point: &[F],
    one: F,
) -> (Vec<Vec<F>>, Vec<Vec<F>>, F)
where
    F: Copy + Default + Add<Output = F> + AddAssign + Mul<Output = F>,
{
    let (mut state, mut witness, mut constant) = (Vec::new(), Vec::new(), F::default());
    for (c, component) in program.components.iter().enumerate() {
        let width = component.layers.last().unwrap().left.len();
        let mut out = vec![F::default(); width + 64 * component.witness_words as usize];
        constant += pullback(&component.residual, wire, components[c], &mut out)
            * active_weight(mu, point, counts[c] as usize, one);
        witness.push(out.split_off(width));
        state.push(out);
    }
    (state, witness, constant)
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
    let mut constant = F::default();
    let weights = program
        .components
        .iter()
        .enumerate()
        .map(|(c, component)| {
            let mut out = vec![F::default(); 64 * component.witness_words as usize];
            constant += pullback(&component.initial, &claim.weights[c], one, &mut out)
                * active_weight(&claim.mu, &claim.point, counts[c] as usize, one);
            out
        })
        .collect();
    (weights, constant)
}
