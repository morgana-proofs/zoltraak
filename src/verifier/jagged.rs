//! Reconcile packed-field claims through the sparse-to-dense jagged reduction.

mod eval {
    include!("jagged_eval.rs");
}

use super::sumcheck;
use crate::claims::{EvaluationClaim, LinearClaim};
use crate::description::Layout;
use crate::error::require;
use crate::transcript::{ONE, ProofTranscript, ZERO, eq_index, grinding_bits};
use crate::{E, Program, Result, Statement};

pub fn combine(claims: &[LinearClaim], lambda: E) -> LinearClaim {
    let (mut scale, mut value) = (ONE, ZERO);
    let mut terms = Vec::new();
    for claim in claims {
        value += scale * claim.value;
        terms.extend(claim.terms.iter().map(|(c, p)| (scale * *c, p.clone())));
        scale *= lambda;
    }
    LinearClaim { terms, value }
}

/// The imported four-state branching program, one live column per instance.
/// Zero-height padding columns are omitted without changing their zero weight.
pub fn weight_at(
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    claim: &LinearClaim,
    dense: &[E],
) -> E {
    E::sum(claim.terms.iter().map(|(scale, point)| {
        let (row, col) = point.split_at(layout.x - 6);
        let (y, z) = col.split_at(layout.y);
        // The donor DP reads through its overflow bit m. Any still-higher row
        // coordinates select zero and contribute their zero-coordinate weight.
        let high = row
            .iter()
            .skip(layout.stack_log + 1)
            .fold(ONE, |v, &r| v * (ONE + r));
        let mut weight = ZERO;
        for (c, component) in program.components.iter().enumerate() {
            let width = component.witness_words as usize;
            let component_weight = *scale * high * eq_index(z, c);
            for instance in 0..statement.counts[c] as usize {
                let start = layout.offsets[c] + instance * width;
                weight += component_weight
                    * eq_index(y, instance)
                    * eval::g_hat_eval(
                        row,
                        dense,
                        start as u64,
                        (start + width) as u64,
                        layout.stack_log,
                    );
            }
        }
        weight
    }))
}

pub fn verify(
    transcript: &mut ProofTranscript,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    claims: &[LinearClaim],
) -> Result<EvaluationClaim> {
    transcript.grind_check(grinding_bits(claims.len().saturating_sub(1) as u128))?;
    let claim = combine(claims, transcript.sample());
    let terminal = sumcheck::verify(transcript, claim.value, layout.stack_log, 2)?;
    let value = transcript.next_scalar()?;
    require(
        terminal.value == value * weight_at(program, statement, layout, &claim, &terminal.point),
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
    use crate::description::{AffineBit, Component, Layer};

    #[test]
    fn jagged_branching_program_matches_dense_weights_including_high_rows() {
        let component = |words| Component {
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
        let p = Program {
            version: 4,
            entry: 0,
            components: vec![component(1), component(3)],
        };
        let s = Statement {
            counts: vec![1, 2],
            public_input: Vec::new(),
            initial_ram: Vec::new(),
            final_ram: Vec::new(),
            read_once: Vec::new(),
            log_inv_rate: 1,
        };
        let dense = vec![E::new(3, 5), E::new(7, 11), E::new(13, 17)];
        for row_vars in [2, 3, 4, 7] {
            let layout = Layout {
                x: row_vars + 6,
                y: 1,
                z: 1,
                product: Default::default(),
                depth: 1,
                tuple_words: 2,
                stack_log: 3,
                words: 7,
                offsets: vec![0, 1],
            };
            let row = (0..row_vars)
                .map(|i| E::new(i as u64 + 19, i as u64 + 23))
                .collect::<Vec<_>>();
            let y = vec![E::new(31, 37)];
            let z = vec![E::new(41, 43)];
            let point = [row.clone(), y.clone(), z.clone()].concat();
            let scale = E::new(47, 53);
            let claim = LinearClaim {
                terms: vec![(scale, point)],
                value: ZERO,
            };
            let mut expected = ZERO;
            for c in 0..2 {
                let width = p.components[c].witness_words as usize;
                for instance in 0..s.counts[c] as usize {
                    for word in 0..width {
                        let index = layout.offsets[c] + instance * width + word;
                        expected += scale
                            * eq_index(&row, word)
                            * eq_index(&y, instance)
                            * eq_index(&z, c)
                            * eq_index(&dense, index);
                    }
                }
            }
            assert_eq!(
                weight_at(&p, &s, &layout, &claim, &dense),
                expected,
                "row variables {row_vars}"
            );
        }
    }
}
