//! Boolean affine matrices and F64 selection matrices become witness claims.

use super::{product::SelectionClaims, sumcheck};
use crate::claims::{EvaluationClaim, LinearClaim};
use crate::description::{Layout, WordSource};
use crate::error::require;
use crate::transcript::{ONE, ProofTranscript, ZERO, eq_eval, eq_index, prefix_weight};
use crate::{E, Program, Result};

/// Per-component wire coefficients and a local instance equality, zero above it.
pub struct Form {
    pub rows: Vec<Vec<E>>,
    pub instance: Vec<Vec<E>>,
    pub value: E,
}

impl Form {
    pub fn evaluate(&self, x: &[E], y: &[E], z: &[E]) -> E {
        E::sum(self.rows.iter().enumerate().map(|(c, row)| {
            let n = self.instance[c].len();
            eq_index(z, c)
                * eq_eval(&self.instance[c], &y[..n])
                * eq_index(&y[n..], 0)
                * E::sum(row.iter().enumerate().map(|(i, &v)| v * eq_index(x, i)))
        }))
    }
}

pub fn selection_form(
    program: &Program,
    layout: &Layout,
    claims: &SelectionClaims,
    lambda: E,
) -> Form {
    let rows = program
        .components
        .iter()
        .enumerate()
        .map(|(c, component)| {
            let mut row = vec![ZERO; component.witness_words as usize];
            let Some(block) = layout.product.blocks[c] else {
                return row;
            };
            let (op, yz) = claims.point.split_at(block.port_vars);
            let (_, high) = yz.split_at(block.instance_vars);
            let component_weight = eq_index(high, block.offset >> block.variables());
            for (ports, scale) in [(&component.left, ONE), (&component.right, lambda)] {
                for (i, tuple) in ports.iter().enumerate() {
                    let weight = scale * eq_index(op, i) * component_weight;
                    for (source, &gamma) in tuple.iter().zip(&claims.gamma) {
                        match source {
                            WordSource::Witness(j) => row[*j as usize] += weight * gamma,
                            WordSource::Constant(_) => {}
                        }
                    }
                }
            }
            row
        })
        .collect();
    Form {
        rows,
        instance: layout
            .product
            .blocks
            .iter()
            .map(|b| {
                b.map_or_else(Vec::new, |b| {
                    claims.point[b.port_vars..b.variables()].to_vec()
                })
            })
            .collect(),
        value: claims.values[0] + lambda * claims.values[1],
    }
}

pub fn selection_constants(
    program: &Program,
    counts: &[u32],
    layout: &Layout,
    claims: &SelectionClaims,
    lambda: E,
) -> E {
    E::sum(
        program
            .components
            .iter()
            .zip(counts)
            .enumerate()
            .map(|(c, (component, &count))| {
                let Some(block) = layout.product.blocks[c] else {
                    return ZERO;
                };
                let (op, yz) = claims.point.split_at(block.port_vars);
                let (y, high) = yz.split_at(block.instance_vars);
                let mut value = ZERO;
                for (ports, scale) in [(&component.left, ONE), (&component.right, lambda)] {
                    for (i, tuple) in ports.iter().enumerate() {
                        let v = E::sum(tuple.iter().zip(&claims.gamma).filter_map(|(s, &g)| {
                            if let WordSource::Constant(v) = s {
                                Some(g * E::new(*v, 0))
                            } else {
                                None
                            }
                        }));
                        value += scale * eq_index(op, i) * v;
                    }
                }
                value
                    * eq_index(high, block.offset >> block.variables())
                    * prefix_weight(y, count as usize)
            }),
    )
}

pub fn verify_form(
    transcript: &mut ProofTranscript,
    layout: &Layout,
    form: &Form,
    x_vars: usize,
) -> Result<EvaluationClaim> {
    let terminal = sumcheck::verify(transcript, form.value, x_vars + layout.y + layout.z, 2)?;
    let witness = transcript.next_scalar()?;
    let (x, yz) = terminal.point.split_at(x_vars);
    let (y, z) = yz.split_at(layout.y);
    require(
        terminal.value == witness * form.evaluate(x, y, z),
        "linear matrix",
    )?;
    Ok(EvaluationClaim {
        point: terminal.point,
        value: witness,
    })
}

pub fn verify_selection(
    transcript: &mut ProofTranscript,
    program: &Program,
    statement: &crate::Statement,
    layout: &Layout,
    claims: &SelectionClaims,
) -> Result<LinearClaim> {
    let lambda = transcript.sample();
    let mut form = selection_form(program, layout, claims, lambda);
    form.value += selection_constants(program, &statement.counts, layout, claims, lambda);
    let claim = verify_form(transcript, layout, &form, layout.x - 6)?;
    Ok(LinearClaim {
        terms: vec![(ONE, claim.point)],
        value: claim.value,
    })
}
