use super::{Execution, ProverState, scalar};
use crate::description::{Layout, WordSource};
use crate::transcript::grinding_bits;
use crate::verifier::product::{Boundary, SelectionClaims};
use crate::{Error, Program, Result, Statement};
use primitives::field::{F64, F128, F128Unreduced};

pub(crate) fn write_boundary(
    ps: &mut ProverState,
    statement: &Statement,
    execution: &Execution,
) -> Result<Boundary> {
    if execution.final_times.len() != statement.initial_ram.len() {
        return Err(Error::Statement("final RAM timestamps"));
    }
    for &time in &execution.final_times {
        ps.add_scalar(F128::new(time as u64, 0));
    }
    Ok(Boundary {
        final_times: execution.final_times.clone(),
    })
}

pub(crate) fn prove(
    ps: &mut ProverState,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    execution: &Execution,
    _boundary: &Boundary,
) -> SelectionClaims {
    let degree = crate::verifier::product::fingerprint_degree(program, statement);
    tracing::info_span!("Fingerprint grind", degree = %degree)
        .in_scope(|| ps.grind(grinding_bits(degree)));
    let gamma = ps.sample_vec(layout.tuple_words);
    let beta = ps.sample();
    let leaf_span = tracing::info_span!("Tuple fingerprints").entered();
    let mut built = (0..2).map(|side| {
        let ports = |c: usize| {
            if side == 0 {
                &program.components[c].left
            } else {
                &program.components[c].right
            }
        };
        let mut order = (0..program.components.len())
            .filter(|&c| layout.product.blocks[c].is_some() && !ports(c).is_empty())
            .collect::<Vec<_>>();
        order.sort_by_key(|&c| layout.product.blocks[c].unwrap().offset);
        let extent = order.last().map_or(1, |&c| {
            let block = layout.product.blocks[c].unwrap();
            block.offset
                + (execution.components[c].instances.len() - 1) * (1 << block.port_vars)
                + ports(c).len()
        });
        let mut values = vec![F128::ONE; extent];
        let mut ones = Vec::new();
        let mut end = 0;
        for c in order {
            let state = &execution.components[c];
            let ports = ports(c);
            let block = layout.product.blocks[c].unwrap();
            let stride = 1usize << block.port_vars;
            let start = block.offset;
            if start > end {
                ones.push(end..start);
            }
            for i in 0..state.instances.len() - 1 {
                if ports.len() < stride {
                    ones.push(start + i * stride + ports.len()..start + (i + 1) * stride);
                }
            }
            end = start + (state.instances.len() - 1) * stride + ports.len();
            // LeanVM leaf.rs::LeafBlock: absorb constants once, then defer all
            // mixed-product reductions until the complete tuple has been summed.
            let forms = ports
                .iter()
                .map(|tuple| {
                    let mut constant = beta;
                    let mut terms: Vec<(usize, F128)> = Vec::new();
                    let mut bits = None;
                    for (source, &g) in tuple.iter().zip(&gamma) {
                        match source {
                            WordSource::Constant(v) => constant += g.mul_base(F64(*v)),
                            WordSource::Witness(j) => {
                                if let Some((_, coefficient)) =
                                    terms.iter_mut().find(|(k, _)| *k == *j as usize)
                                {
                                    *coefficient += g;
                                } else {
                                    terms.push((*j as usize, g));
                                }
                            }
                            WordSource::Affine(_) => {
                                let row = bits.get_or_insert_with(|| {
                                    vec![
                                        F128::ZERO;
                                        64 * program.components[c].witness_words as usize
                                    ]
                                });
                                constant +=
                                    crate::verifier::linear::pullback(source, g, row, |v| {
                                        F128::from(F64(v))
                                    });
                            }
                        }
                    }
                    (constant, terms, bits)
                })
                .collect::<Vec<_>>();
            let inputs = state
                .instances
                .iter()
                .map(|w| w.words())
                .collect::<Vec<_>>();
            let affine = forms
                .iter()
                .map(|(_, _, bits)| {
                    bits.as_ref()
                        .map(|w| super::bit_linear::BitProjection::new(w).apply(&inputs))
                })
                .collect::<Vec<_>>();
            parallel::chunks_mut(&mut values[start..end], 128 * stride, |task, out| {
                for (i, row) in out.chunks_mut(stride).enumerate() {
                    let words = inputs[128 * task + i];
                    for ((leaf, (constant, terms, _)), affine) in
                        row.iter_mut().zip(&forms).zip(&affine)
                    {
                        let sum = terms.iter().fold(F128Unreduced::ZERO, |sum, &(j, g)| {
                            sum ^ g.mul_base_unreduced(words[j])
                        });
                        *leaf = *constant
                            + sum.reduce()
                            + affine.as_ref().map_or(F128::ZERO, |v| v[128 * task + i]);
                    }
                }
            });
        }
        if end < extent {
            ones.push(end..extent);
        }
        (values, ones)
    });
    let (left, left_ones) = built.next().unwrap();
    let (right, right_ones) = built.next().unwrap();
    let leaves = [left, right];
    let identities = [left_ones, right_ones];
    drop(leaf_span);
    let (point, values) = tracing::info_span!("Product GKR").in_scope(|| {
        crate::kernels::product_gkr::prove_products(layout.operation_vars(), leaves, identities, ps)
    });
    let point = point.into_iter().map(scalar).collect::<Vec<_>>();
    let values = std::array::from_fn(|side| {
        scalar(values[side])
            + crate::transcript::ONE
            + (scalar(beta) + crate::transcript::ONE)
                * crate::verifier::product::active_weight(program, statement, layout, &point, side)
    });
    SelectionClaims {
        point,
        values,
        gamma: gamma.into_iter().map(scalar).collect(),
    }
}
