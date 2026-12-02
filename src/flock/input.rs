//! Borrow generated operands; recompute only for raw/custom or mutated rows.

use super::PreparedChecks;
use crate::prover::Execution;
use crate::{Program, Result};
use std::borrow::Cow;

pub(super) struct Row<'a> {
    pub z: flock_core::checks::WordSlice<'a>,
    pub ab: [Cow<'a, [u64]>; 2],
}

pub(super) fn collect<'a>(
    program: &Program,
    execution: &'a Execution,
    prepared: &PreparedChecks,
) -> Result<Vec<Vec<Row<'a>>>> {
    program
        .components
        .iter()
        .zip(&execution.components)
        .enumerate()
        .map(|(i, (component, state))| {
            let constant = prepared.component(i)?.constant;
            Ok(state
                .instances
                .iter()
                .map(|w| {
                    let z = w.word_view().flock();
                    let ab = if let Some(ab) = w.check_operands() {
                        ab.map(Cow::Borrowed)
                    } else if component.relation == crate::description::LocalRelation::KeccakF1600 {
                        crate::programs::keccak_flock::operands(primitives::cast_slice(w.words())).map(Cow::Owned)
                    } else {
                        let words: &[u64] = primitives::cast_slice(w.words());
                        let pin = (words[constant / 64] >> (constant % 64)) & 1;
                        [&component.layers[0].left, &component.layers[0].right].map(|rows| {
                            let mut out = vec![0; words.len()];
                            for (i, row) in rows.iter().enumerate() {
                                let value = row
                                    .terms
                                    .iter()
                                    .fold(if row.constant { pin } else { 0 }, |v, &j| {
                                        v ^ ((words[j as usize / 64] >> (j % 64)) & 1)
                                    });
                                out[i / 64] |= value << (i % 64);
                            }
                            Cow::Owned(out)
                        })
                    };
                    Row { z, ab }
                })
                .collect())
        })
        .collect()
}
