#![cfg_attr(feature = "flock", allow(dead_code))]

// SPDX-License-Identifier: MIT OR Apache-2.0
//! LeanVM experimental open.rs, on component input views rather than Keccak round states.
use super::BLOCK_WORDS;
use super::column_fold::{ColumnFold, MIN_WEIGHTS};
use super::witness::{InputBlock, PackedInputs};
use crate::description::Layout;
use crate::prover::ProverState;
use primitives::bit_fold::{BLOCK as ROWS, BitFold};
use primitives::field::{F128, F128Unreduced, mul_unreduced4};
use primitives::multilinear::{eq_table, interp, poly_eval};
use std::sync::Arc;
struct PackFold {
    run_vars: usize,
    high_point: Vec<F128>,
    fold: BitFold,
    chunks: usize,
}
impl PackFold {
    fn new(point: &[F128], run_vars: usize) -> Self {
        let _span = tracing::info_span!("Opening maps").entered();
        let low = eq_table(&point[..5 + run_vars]);
        // Bit `w` of byte `4 * block + p` of a row is pack `p + 4 * w` of the run's block. A run has
        // eight blocks but at small batches, and the bytes past it weigh nothing.
        let weights: Vec<F128> = (0..(32usize << run_vars).max(64))
            .map(|b| {
                let (block, p, w) = (b / 32, b / 8 % 4, b % 8);
                low.get(32 * block + 4 * w + p)
                    .copied()
                    .unwrap_or(F128::ZERO)
            })
            .collect();
        let fold = BitFold::new(&weights);
        Self {
            run_vars,
            high_point: point[5 + run_vars..].to_vec(),
            fold,
            chunks: weights.len() / 8,
        }
    }
    fn position(&self, input: &dyn PackedInputs, runs: &[F128], j: usize) -> [F128; ROWS] {
        match self.chunks {
            8 => fold_position::<8>(input, self, runs, j),
            16 => fold_position::<16>(input, self, runs, j),
            32 => fold_position::<32>(input, self, runs, j),
            _ => unreachable!(),
        }
    }
}

/// The donor's same byte-map opening fold, reading native sixteen-instance blocks.
struct CompactFold {
    run_vars: usize,
    point: Vec<F128>,
    fold: ColumnFold,
    chunks: usize,
}
impl CompactFold {
    fn new(point: &[F128], run_vars: usize) -> Self {
        let mut weights = eq_table(&point[..run_vars]);
        weights.resize(weights.len().max(MIN_WEIGHTS), F128::ZERO);
        Self {
            run_vars,
            point: point.to_vec(),
            chunks: weights.len() / 8,
            fold: ColumnFold::new(&weights),
        }
    }
    fn position(&self, input: &dyn PackedInputs, runs: &[F128], j: usize) -> [F128; ROWS] {
        match self.chunks {
            1 => self.fold_columns::<1>(input, runs, j),
            2 => self.fold_columns::<2>(input, runs, j),
            4 => self.fold_columns::<4>(input, runs, j),
            8 => self.fold_columns::<8>(input, runs, j),
            16 => self.fold_columns::<16>(input, runs, j),
            32 => self.fold_columns::<32>(input, runs, j),
            _ => unreachable!(),
        }
    }
    fn fold_columns<const CHUNKS: usize>(
        &self,
        input: &dyn PackedInputs,
        runs: &[F128],
        j: usize,
    ) -> [F128; ROWS] {
        let packs_per_run = 1 << self.run_vars;
        let mut acc = [F128Unreduced::ZERO; ROWS];
        for (run, &scale) in runs.iter().enumerate() {
            let begin = run * packs_per_run;
            let n = (input.written() - begin).min(packs_per_run);
            let mut cols = [[0u8; ROWS]; CHUNKS];
            for (byte, column) in cols.iter_mut().take(n.div_ceil(8)).enumerate() {
                let mut bytes = [0u8; 64];
                for (p, row) in bytes.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                    if 8 * byte + p >= n {
                        break;
                    }
                    let InputBlock::Pack16(pack) = input.block(begin + 8 * byte + p) else {
                        unreachable!("compact input block")
                    };
                    for dz in 0..4 {
                        row[2 * dz..][..2].copy_from_slice(&pack[j + dz].to_le_bytes());
                    }
                }
                primitives::bits::bit_transpose_64bytes(&bytes, column);
            }
            let mut sums = [F128::ZERO; ROWS];
            self.fold.fold_columns(&cols, &mut sums);
            accumulate(&mut acc, scale, sums);
        }
        acc.map(|sum| sum.reduce())
    }
}

fn fold_position<const CHUNKS: usize>(
    witness: &dyn PackedInputs,
    common: &PackFold,
    runs: &[F128],
    j: usize,
) -> [F128; ROWS] {
    let written = witness.written();
    let PackFold { run_vars, fold, .. } = common;
    let run_vars = *run_vars;
    // A task per four positions `j ..` of a lane, row `16 * dz + i` being instance `i` of a pack
    // at `j + dz`.
    let mut acc = [F128Unreduced::ZERO; ROWS];
    for (run, &scale) in runs.iter().enumerate() {
        let mut cols = [[0u8; ROWS]; CHUNKS];
        for block in 0..(1 << run_vars).min(written - (run << run_vars)) {
            for dz in 0..4 {
                let InputBlock::Block512(input) = witness.block((run << run_vars) + block) else {
                    unreachable!("wide input block")
                };
                let words = *super::words(input, j + dz);
                // Byte `16 * p + i` gathers instance `i` of pack `p + 4 * w` at bit `w`.
                let mut gathered = [0u8; 64];
                primitives::bits::bit_transpose_64bytes(&le_bytes(&words), &mut gathered);
                for (p, gathered) in gathered.as_chunks::<16>().0.iter().enumerate() {
                    cols[4 * block + p][16 * dz..][..16].copy_from_slice(gathered);
                }
            }
        }
        let mut sums = [F128::ZERO; ROWS];
        fold.fold_columns(&cols, &mut sums);
        accumulate(&mut acc, scale, sums);
    }
    std::array::from_fn(|r| acc[r].reduce())
}

/// Donor four-way products, accumulated before the common field reduction.
fn accumulate(acc: &mut [F128Unreduced; ROWS], scale: F128, values: [F128; ROWS]) {
    for (out, &values) in acc
        .as_chunks_mut::<4>()
        .0
        .iter_mut()
        .zip(values.as_chunks::<4>().0)
    {
        for (out, product) in out.iter_mut().zip(mul_unreduced4([scale; 4], values)) {
            *out ^= product;
        }
    }
}

/// Finish the sixteen low instance coordinates in the same four-position job,
/// instead of materializing and then serially contracting a sixteen-wide table.
fn collapse(values: [F128; ROWS], low: &[F128]) -> [F128; 4] {
    let mut out = [F128Unreduced::ZERO; 4];
    for (i, &weight) in low.iter().enumerate() {
        let values = std::array::from_fn(|dz| values[16 * dz + i]);
        for (out, product) in out.iter_mut().zip(mul_unreduced4([weight; 4], values)) {
            *out ^= product;
        }
    }
    out.map(F128Unreduced::reduce)
}

/// Byte `b` of word `x` at `8 * x + b`.
fn le_bytes(words: &[u64; BLOCK_WORDS]) -> [u8; 64] {
    let mut bytes = [0u8; 64];
    for (bytes, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(words) {
        *bytes = word.to_le_bytes();
    }
    bytes
}

/// The sum over rows of the two tables' dot product: its round values at `0` and infinity.
fn round_values(a: &[F128], b: &[F128], width: usize) -> (F128, F128) {
    let mut zero = F128::ZERO;
    let mut infinity = F128::ZERO;
    for (a, b) in a.chunks_exact(2 * width).zip(b.chunks_exact(2 * width)) {
        for j in 0..width {
            zero += a[j] * b[j];
            infinity += (a[j] + a[width + j]) * (b[j] + b[width + j]);
        }
    }
    (zero, infinity)
}

fn fold(table: &[F128], width: usize, challenge: F128) -> Vec<F128> {
    table
        .chunks_exact(2 * width)
        .flat_map(|pair| (0..width).map(move |j| interp(pair[j], pair[width + j], challenge)))
        .collect()
}

/// Evaluate all committed bit planes at one common instance point.
/// Uses the donor's packed-input kernels for both native layouts.
pub(crate) fn at_instance(inputs: &[Arc<dyn PackedInputs>], point: &[F128]) -> Vec<Vec<F128>> {
    let _span = tracing::info_span!("Component opening fold").entered();
    let head = point.len().min(4);
    let high = &point[head..];
    let mut physical_high = high.to_vec();
    physical_high.resize(high.len().max(5), F128::ZERO);
    // A component's physical live extent chooses the existing kernel width.
    // Query coordinates beyond that extent remain in its high run weight,
    // where zero-extension contributes (1+r), even when a challenge is 0 or 1.
    let shapes = inputs
        .iter()
        .map(|input| {
            if input.written() == 0 {
                return None;
            }
            let wide = matches!(input.block(0), InputBlock::Block512(_));
            let vars = crate::description::ceil_log(input.written()).min(if wide { 3 } else { 8 });
            Some((wide, vars))
        })
        .collect::<Vec<_>>();
    let common = (0..=3)
        .map(|vars| {
            shapes
                .contains(&Some((true, vars)))
                .then(|| PackFold::new(&physical_high, vars))
        })
        .collect::<Vec<_>>();
    let compact = (0..=8)
        .map(|vars| {
            shapes
                .contains(&Some((false, vars)))
                .then(|| CompactFold::new(high, vars))
        })
        .collect::<Vec<_>>();
    let mut low = eq_table(&point[..head]);
    low.resize(16, F128::ZERO);
    let plans = inputs
        .iter()
        .zip(shapes)
        .map(|(input, shape)| {
            let Some((wide, vars)) = shape else {
                return (input.as_ref(), false, 0, Vec::new());
            };
            let runs = if wide {
                let map = common[vars].as_ref().unwrap();
                super::eq_prefix(&map.high_point, input.written().div_ceil(1 << map.run_vars))
            } else {
                let map = compact[vars].as_ref().unwrap();
                super::eq_prefix(
                    &map.point[map.run_vars..],
                    input.written().div_ceil(1 << map.run_vars),
                )
            };
            (input.as_ref(), wide, vars, runs)
        })
        .collect::<Vec<_>>();
    let mut out = inputs
        .iter()
        .map(|input| vec![F128::ZERO; input.input_bits()])
        .collect::<Vec<_>>();
    let mut jobs = out
        .iter_mut()
        .zip(&plans)
        .filter(|(_, plan)| plan.0.written() != 0)
        .flat_map(|(out, plan)| {
            out.chunks_mut(4)
                .enumerate()
                .map(move |(task, out)| (plan, 4 * task, out))
        })
        .collect::<Vec<_>>();
    let _fold = tracing::info_span!("Opening fold").entered();
    parallel::chunks_mut(&mut jobs, 1, |_, jobs| {
        let ((input, wide, vars, runs), j, out) = &mut jobs[0];
        let values = if *wide {
            common[*vars].as_ref().unwrap().position(*input, runs, *j)
        } else {
            compact[*vars].as_ref().unwrap().position(*input, runs, *j)
        };
        out.copy_from_slice(&collapse(values, &low));
    });
    out
}

/// Donor word/component opening rounds, carrying 64 bit slices.
pub(crate) fn prove_local(
    ps: &mut ProverState,
    mut a: Vec<Vec<F128>>,
    mut b: Vec<Vec<F128>>,
    layout: &Layout,
    mut value: F128,
) -> (Vec<F128>, [F128; 64]) {
    let word_vars = layout.x - 6;
    let mut point = Vec::new();
    for _ in 0..word_vars {
        let mut values = (F128::ZERO, F128::ZERO);
        for (a, b) in a.iter_mut().zip(&mut b) {
            if (a.len() / 64) % 2 == 1 {
                a.extend_from_slice(&[F128::ZERO; 64]);
                b.extend_from_slice(&[F128::ZERO; 64]);
            }
            let message = round_values(a, b, 64);
            values.0 += message.0;
            values.1 += message.1;
        }
        let coeffs = [values.0, value + values.1, values.1];
        ps.add_round_poly(&coeffs, false);
        let r = ps.sample();
        value = poly_eval(&coeffs, r);
        point.push(r);
        for (a, b) in a.iter_mut().zip(&mut b) {
            *a = fold(a, 64, r);
            *b = fold(b, 64, r);
        }
    }
    let (mut a, mut b) = (a.concat(), b.concat());
    for _ in 0..layout.z {
        if (a.len() / 64) % 2 == 1 {
            a.extend_from_slice(&[F128::ZERO; 64]);
            b.extend_from_slice(&[F128::ZERO; 64]);
        }
        let (zero, infinity) = round_values(&a, &b, 64);
        let coeffs = [zero, value + infinity, infinity];
        ps.add_round_poly(&coeffs, false);
        let r = ps.sample();
        value = poly_eval(&coeffs, r);
        point.push(r);
        a = fold(&a, 64, r);
        b = fold(&b, 64, r);
    }
    let values: [F128; 64] = a.try_into().unwrap();
    ps.add_scalars(&values);
    (point, values)
}

#[cfg(test)]
mod tests {
    use super::super::witness::{CompactCircuit, CompiledCircuit, PackedCircuit};
    use super::*;
    use crate::description::{AffineBit, Component, Layer};
    use primitives::field::F64;

    #[test]
    fn compact_openings_match_wide_at_pack_and_run_boundaries() {
        let plans = [1u32, 3, 2].map(|width| {
            Arc::new(CompiledCircuit::new(&Component {
                witness_words: width,
                initial: (0..64 * width).map(AffineBit::wire).collect(),
                layers: vec![Layer {
                    left: vec![AffineBit::default(); 64],
                    right: vec![AffineBit::default(); 64],
                    add: (0..64).map(AffineBit::wire).collect(),
                }],
                residual: vec![AffineBit::default(); 64],
                left: Vec::new(),
                right: Vec::new(),
            }))
        });
        for count in [
            0usize, 1, 3, 15, 16, 17, 31, 32, 33, 511, 512, 513, 4095, 4096, 4097,
        ] {
            let counts = [0, count, count + 1];
            let widths = [1, 3, 2];
            let words = counts
                .iter()
                .enumerate()
                .map(|(c, &n)| {
                    (0..n)
                        .map(|i| {
                            (0..widths[c])
                                .map(|w| {
                                    F64((i as u64 + 7)
                                        .wrapping_mul(0x9e3779b97f4a7c15)
                                        .wrapping_add((71 * w + 13 * c) as u64)
                                        .rotate_left(11 * w as u32))
                                })
                                .collect::<Vec<_>>()
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let compact = words
                .iter()
                .zip(&plans)
                .map(|(rows, plan)| {
                    let inputs = rows.iter().map(Vec::as_slice).collect::<Vec<_>>();
                    Arc::new(CompactCircuit::generate(plan.clone(), &inputs))
                        as Arc<dyn PackedInputs>
                })
                .collect::<Vec<_>>();
            let wide = words
                .iter()
                .zip(&plans)
                .map(|(rows, plan)| {
                    let inputs = rows.iter().map(Vec::as_slice).collect::<Vec<_>>();
                    Arc::new(PackedCircuit::generate(plan.clone(), &inputs))
                        as Arc<dyn PackedInputs>
                })
                .collect::<Vec<_>>();
            let mixed = vec![compact[0].clone(), compact[1].clone(), wide[2].clone()];
            for extra in [0, 3] {
                let vars = crate::description::ceil_log(count + 1) + extra;
                for exceptional in [false, true] {
                    let mut point = (0..vars)
                        .map(|i| F128::new(17 * i as u64 + 1, 13 * i as u64 + 3))
                        .collect::<Vec<_>>();
                    if exceptional && vars != 0 {
                        point[vars / 2] = F128::ONE;
                        point[0] = F128::ZERO;
                    }
                    let weights = super::super::eq_prefix(&point, count + 1);
                    let expected = words
                        .iter()
                        .zip(widths)
                        .map(|(rows, width)| {
                            let mut out = vec![F128::ZERO; 64 * width];
                            for (i, row) in rows.iter().enumerate() {
                                for (w, word) in row.iter().enumerate() {
                                    for b in 0..64 {
                                        if word.0 >> b & 1 != 0 {
                                            out[64 * w + b] += weights[i];
                                        }
                                    }
                                }
                            }
                            out
                        })
                        .collect::<Vec<_>>();
                    for inputs in [&compact, &wide, &mixed] {
                        assert_eq!(
                            at_instance(inputs, &point),
                            expected,
                            "count{count}, extra{extra}, exceptional{exceptional}"
                        );
                    }
                }
            }
        }
    }
}
