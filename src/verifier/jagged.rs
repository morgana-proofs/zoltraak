//! Reconcile packed-field claims through the sparse-to-dense jagged reduction.

mod eval {
    include!("jagged_eval.rs");
}

use super::sumcheck;
use crate::claims::EvaluationClaim;
use crate::description::{Layout, instance_blocks};
use crate::error::require;
use crate::transcript::{ONE, ProofTranscript, ZERO, eq_index};
use crate::{E, Program, Result, Statement};

/// One imported four-state branching program per dyadic instance block.
/// Within a block, low instance bits precede word bits in the flat index.
pub fn weight_at(
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    claim: &EvaluationClaim,
    dense: &[E],
) -> E {
    let _span = super::profile::span!("Verify jagged weight");
    let (row, col) = claim.point.split_at(layout.x - 6);
    let (y, z) = col.split_at(layout.y);
    let mut coordinates = Vec::with_capacity(row.len() + y.len());
    let mut weight = ZERO;
    for (c, component) in program.components.iter().enumerate() {
        let _span = super::profile::span!("Verify jagged component", component_id = c);
        let width = component.witness_words as usize;
        let component_weight = eq_index(z, c);
        for block in instance_blocks(statement.counts[c] as usize) {
            let _span = super::profile::span!("Verify jagged block");
            coordinates.clear();
            coordinates.extend_from_slice(&y[..block.variables]);
            coordinates.extend_from_slice(row);
            // The donor DP includes its overflow bit. Still-higher coordinates
            // select zero and contribute their zero-coordinate weight.
            let high = coordinates
                .iter()
                .skip(layout.stack_log + 1)
                .fold(ONE, |v, &r| v * (ONE + r));
            let start = layout.offsets[c] + block.start * width;
            weight += component_weight
                * eq_index(&y[block.variables..], block.start >> block.variables)
                * high
                * eval::g_hat_eval(
                    &coordinates,
                    dense,
                    start as u64,
                    (start + block.count() * width) as u64,
                    layout.stack_log,
                );
        }
    }
    weight
}

pub fn verify(
    transcript: &mut ProofTranscript,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    claim: &EvaluationClaim,
) -> Result<EvaluationClaim> {
    let _span = super::profile::span!("Verify jagged");
    let terminal = sumcheck::verify(transcript, claim.value, layout.stack_log, 2)?;
    let value = transcript.next_scalar()?;
    require(
        terminal.value == value * weight_at(program, statement, layout, claim, &terminal.point),
        "jagged",
    )?;
    Ok(EvaluationClaim {
        point: terminal.point,
        value,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::description::{AffineBit, Component, Layer, ceil_log};

    #[test]
    fn dyadic_block_weights_match_dense_matrix_including_padding_and_aligned_ends() {
        let component = |words| Component {
            relation: Default::default(),
            witness_words: words,
            initial: (0..64 * words).map(AffineBit::wire).collect(),
            residual: vec![AffineBit::wire(0)],
            layers: vec![Layer {
                left: vec![AffineBit::default()],
                add: vec![AffineBit::default()],
                right: vec![AffineBit::constant(true)],
            }],
            left: Vec::new(),
            right: Vec::new(),
        };
        let cases: &[&[(u32, u32)]] = &[
            &[(1, 1)],
            &[(3, 2)],
            &[(1, 2), (3, 2)], // The exclusive end equals the full flat domain.
            &[(3, 1), (5, 13), (9, 0)],
            &[(3, 3), (5, 17), (2, 31), (7, 33)],
            &[(1, 1), (3, 511), (5, 512), (7, 513)],
        ];
        for &shapes in cases {
            let p = Program {
                version: crate::PROTOCOL_VERSION,
                entry: 0,
                components: shapes.iter().map(|&(w, _)| component(w)).collect(),
            };
            let s = Statement {
                counts: shapes.iter().map(|&(_, n)| n).collect(),
                public_input: Vec::new(),
                initial_ram: Vec::new(),
                final_ram: Vec::new(),
                read_once: Vec::new(),
                log_inv_rate: 1,
            };
            let mut words = 0;
            let offsets = shapes
                .iter()
                .map(|&(w, n)| {
                    let start = words;
                    words += w as usize * n as usize;
                    start
                })
                .collect::<Vec<_>>();
            let row_bits = ceil_log(shapes.iter().map(|&(w, _)| w as usize).max().unwrap());
            for row_vars in [row_bits, row_bits + 1, row_bits + 13] {
                let layout = Layout {
                    x: row_vars + 6,
                    y: ceil_log(s.counts.iter().copied().max().unwrap() as usize),
                    z: ceil_log(shapes.len()),
                    product: Default::default(),
                    depth: 1,
                    tuple_words: 2,
                    stack_log: ceil_log(words),
                    words,
                    offsets: offsets.clone(),
                    keccak: vec![],
                    gkr: Default::default(),
                };
                let field = |i: usize| E::new(17 * i as u64 + 3, 23 * i as u64 + 5);
                let row = (0..row_vars).map(field).collect::<Vec<_>>();
                let y = (0..layout.y).map(|i| field(31 + i)).collect::<Vec<_>>();
                let z = (0..layout.z).map(|i| field(47 + i)).collect::<Vec<_>>();
                let dense = (0..layout.stack_log)
                    .map(|i| field(59 + i))
                    .collect::<Vec<_>>();
                let claim = EvaluationClaim {
                    point: [row.clone(), y.clone(), z.clone()].concat(),
                    value: ZERO,
                };
                let mut expected = ZERO;
                for (c, &(w, n)) in shapes.iter().enumerate() {
                    for instance in 0..n as usize {
                        // Independent block lookup: the highest bit where i and n
                        // differ identifies the dyadic interval containing i.
                        let h = (instance ^ n as usize).ilog2() as usize;
                        let b = instance >> h << h;
                        for word in 0..w as usize {
                            let index = offsets[c] + b * w as usize + (word << h) + (instance - b);
                            expected += eq_index(&row, word)
                                * eq_index(&y, instance)
                                * eq_index(&z, c)
                                * eq_index(&dense, index);
                        }
                    }
                }
                assert_eq!(
                    weight_at(&p, &s, &layout, &claim, &dense),
                    expected,
                    "shapes={shapes:?}, row variables {row_vars}"
                );
            }
        }
    }
}
