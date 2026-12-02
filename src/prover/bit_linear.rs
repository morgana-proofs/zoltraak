//! Prepared Boolean linear projections through the donor's byte-map kernels.

use super::Execution;
use super::word_view::WordAccess;
use primitives::bit_fold::{BLOCK, BitFold};
#[cfg(test)]
use primitives::field::F64;
use primitives::field::F128;

pub(crate) struct BitProjection(Vec<(usize, ProjectionFold)>);

// Fold adjacent words together: one input transpose and one output transpose
// per 1024 bits, rather than per word. Keep the maps bounded as before.
const WORDS: usize = if cfg!(feature = "flock") { 16 } else { 1 };
const BITS: usize = 64 * WORDS;

struct ProjectionFold {
    words: usize,
    fold: BitFold,
}

fn prepare(weights: &[F128]) -> ProjectionFold {
    let mut padded = [F128::ZERO; BITS];
    padded[..weights.len()].copy_from_slice(weights);
    let words = (weights.len() / 64).next_power_of_two();
    ProjectionFold {
        words,
        fold: BitFold::new(&padded[..64 * words]),
    }
}

impl ProjectionFold {
    fn apply<T: WordAccess>(&self, word: usize, inputs: &[T], out: &mut [F128]) {
        match self.words {
            1 => self.apply_width::<8, _>(word, inputs, out),
            2 => self.apply_width::<16, _>(word, inputs, out),
            4 => self.apply_width::<32, _>(word, inputs, out),
            8 => self.apply_width::<64, _>(word, inputs, out),
            16 => self.apply_width::<128, _>(word, inputs, out),
            _ => unreachable!(),
        }
    }

    fn apply_width<const BYTES: usize, T: WordAccess>(
        &self,
        word: usize,
        inputs: &[T],
        out: &mut [F128],
    ) {
        let mut rows = [[0u8; BYTES]; BLOCK];
        for (row, input) in rows.iter_mut().zip(inputs) {
            for (out, value) in row
                .as_chunks_mut::<8>()
                .0
                .iter_mut()
                .zip((word..input.len().min(word + BYTES / 8)).map(|i| input.word(i)))
            {
                *out = value.0.to_le_bytes();
            }
        }
        let mut sums = [F128::ZERO; BLOCK];
        self.fold.fold_block(&rows[..inputs.len()], &mut sums);
        for (out, sum) in out.iter_mut().zip(sums) {
            *out += sum;
        }
    }
}

impl BitProjection {
    pub(crate) fn new(weights: &[F128]) -> Self {
        let _span = tracing::info_span!("Projection maps").entered();
        assert!(weights.len().is_multiple_of(64));
        let words = weights
            .chunks(BITS)
            .enumerate()
            .filter(|(_, w)| w.iter().any(|&v| v != F128::ZERO))
            .collect::<Vec<_>>();
        Self(parallel::map_collect(words.len(), |i| {
            let (word, weights) = words[i];
            (word * WORDS, prepare(weights))
        }))
    }

    pub(crate) fn apply<T: WordAccess>(&self, inputs: &[T]) -> Vec<F128> {
        let _span = tracing::info_span!("Projection apply").entered();
        let mut out = Vec::with_capacity(inputs.len() + 1);
        out.resize(inputs.len(), F128::ZERO);
        parallel::chunks_mut(&mut out, BLOCK, |task, out| {
            self.apply_block(&inputs[BLOCK * task..][..out.len()], out);
        });
        out
    }

    fn apply_block<T: WordAccess>(&self, inputs: &[T], out: &mut [F128]) {
        debug_assert_eq!(inputs.len(), out.len());
        debug_assert!(inputs.len() <= BLOCK);
        for (word, fold) in &self.0 {
            fold.apply(*word, inputs, out);
        }
    }
}

pub(crate) fn project(execution: &Execution, weights: &[Vec<F128>]) -> Vec<Vec<F128>> {
    project_many(execution, &[weights]).pop().unwrap()
}

/// Reuse one bounded projection queue across all outstanding claim/component rows.
pub(crate) fn project_many(execution: &Execution, weights: &[&[Vec<F128>]]) -> Vec<Vec<Vec<F128>>> {
    // Read user-owned witness objects only on the caller; the dispatches below
    // borrow plain word slices and prepared maps, without requiring Send on Any.
    let inputs = execution
        .components
        .iter()
        .enumerate()
        .map(|(c, state)| {
            if !weights.iter().any(|rows| !rows[c].is_empty()) {
                return Vec::new();
            }
            state
                .instances
                .iter()
                .map(|w| {
                    #[cfg(feature = "flock")]
                    {
                        w.word_view()
                    }
                    #[cfg(not(feature = "flock"))]
                    {
                        w.words()
                    }
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let requests = weights
        .iter()
        .flat_map(|rows| rows.iter().enumerate())
        .collect::<Vec<_>>();
    let sources = requests
        .iter()
        .map(|&(c, row)| {
            if row.is_empty() {
                Vec::new()
            } else {
                inputs[c].clone()
            }
        })
        .collect::<Vec<_>>();
    let rows = requests
        .iter()
        .map(|&(_, row)| row.as_slice())
        .collect::<Vec<_>>();
    let mut projected = project_rows(&sources, &rows, 16 * parallel::num_threads()).into_iter();
    weights
        .iter()
        .map(|_| projected.by_ref().take(inputs.len()).collect())
        .collect()
}

fn project_rows<T: WordAccess + Clone>(
    inputs: &[Vec<T>],
    weights: &[&[F128]],
    capacity: usize,
) -> Vec<Vec<F128>> {
    let maps = weights
        .iter()
        .enumerate()
        .flat_map(|(c, row)| {
            assert!(row.len().is_multiple_of(64));
            let present = !inputs[c].is_empty();
            row.chunks(BITS)
                .enumerate()
                .filter(move |(_, w)| present && w.iter().any(|&v| v != F128::ZERO))
                .map(move |(word, w)| (c, word * WORDS, w))
        })
        .collect::<Vec<_>>();
    let mut out = inputs
        .iter()
        .map(|input| {
            let mut values = Vec::with_capacity(input.len() + 1);
            values.resize(input.len(), F128::ZERO);
            values
        })
        .collect::<Vec<_>>();
    // Keep the live weight maps bounded independently of component count.
    for maps in maps.chunks(capacity) {
        let first = maps[0].0;
        let end = maps.last().unwrap().0 + 1;
        let mut projections = (first..end)
            .map(|_| BitProjection(Vec::new()))
            .collect::<Vec<_>>();
        {
            let _span = tracing::info_span!("Projection maps").entered();
            let prepared = parallel::map_collect(maps.len(), |i| {
                let (c, word, w) = maps[i];
                (c, word, prepare(w))
            });
            for (c, word, fold) in prepared {
                projections[c - first].0.push((word, fold));
            }
        }
        let _span = tracing::info_span!("Projection apply").entered();
        let mut jobs = out[first..end]
            .iter_mut()
            .enumerate()
            .flat_map(|(c, values)| {
                let projection = &projections[c];
                let source = inputs[first + c].as_slice();
                values
                    .chunks_mut(BLOCK)
                    .enumerate()
                    .map(move |(block, values)| {
                        (projection, &source[BLOCK * block..][..values.len()], values)
                    })
            })
            .collect::<Vec<_>>();
        parallel::chunks_mut(&mut jobs, 1, |_, job| {
            let (projection, input, out) = &mut job[0];
            projection.apply_block(input, out);
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_word_batches_accumulate_across_components_and_instance_blocks() {
        let widths = [0usize, 37, 1, 0, 73];
        let counts = [0usize, 3, 129, 0, 65];
        let words = widths
            .iter()
            .zip(counts)
            .enumerate()
            .map(|(c, (&width, count))| {
                (0..count)
                    .map(|i| {
                        (0..width)
                            .map(|w| F64((17 * i + 13 * w + c + 3) as u64))
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let inputs = words
            .iter()
            .map(|rows| rows.iter().map(Vec::as_slice).collect::<Vec<_>>())
            .collect::<Vec<_>>();
        let weights = widths
            .iter()
            .map(|&w| {
                (0..64 * w)
                    .map(|b| {
                        if b / 64 % 5 == 1 {
                            F128::ZERO
                        } else {
                            F128::new((11 * b + 7) as u64, (23 * b + 3) as u64)
                        }
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        for capacity in [1, 7, 16, 31] {
            let rows = weights.iter().map(Vec::as_slice).collect::<Vec<_>>();
            let actual = project_rows(&inputs, &rows, capacity);
            for (c, rows) in words.iter().enumerate() {
                let expected = rows
                    .iter()
                    .map(|words| {
                        weights[c]
                            .iter()
                            .enumerate()
                            .filter(|(b, _)| words[b / 64].0 >> (b % 64) & 1 == 1)
                            .map(|(_, &w)| w)
                            .sum::<F128>()
                    })
                    .collect::<Vec<_>>();
                assert_eq!(actual[c], expected);
            }
        }
    }

    #[test]
    fn byte_map_projection_matches_independent_bit_sum() {
        let weights = (0..192)
            .map(|i| {
                if (64..128).contains(&i) {
                    F128::ZERO
                } else {
                    F128::new((7 * i + 3) as u64, (17 * i + 5) as u64)
                }
            })
            .collect::<Vec<_>>();
        let projection = BitProjection::new(&weights);
        for count in [0usize, 1, 3, 16, 63, 64, 65, 513] {
            let words = (0..count)
                .map(|i| {
                    (0..3)
                        .map(|j| {
                            F64((i as u64 + 5)
                                .wrapping_mul(0x9e3779b97f4a7c15)
                                .rotate_left((13 * j) as u32))
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let inputs = words.iter().map(Vec::as_slice).collect::<Vec<_>>();
            let actual = projection.apply(&inputs);
            let expected = words
                .iter()
                .map(|w| {
                    weights
                        .iter()
                        .enumerate()
                        .filter(|(b, _)| w[b / 64].0 >> (b % 64) & 1 == 1)
                        .map(|(_, &v)| v)
                        .sum::<F128>()
                })
                .collect::<Vec<_>>();
            assert_eq!(actual, expected, "count={count}");
        }
    }
}
