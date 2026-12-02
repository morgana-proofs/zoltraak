#![cfg_attr(feature = "flock", allow(dead_code))]
// SPDX-License-Identifier: MIT OR Apache-2.0
//! LeanVM experimental open.rs, on component input views rather than Keccak round states.
use super::BLOCK_WORDS;
use super::column_fold::{ColumnFold, MIN_WEIGHTS};
use super::witness::{InputBlock, PackedInputs};
use crate::description::Layout;
use crate::prover::ProverState;
#[cfg(feature = "flock")]
use crate::prover::word_view::WordAccess;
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
#[cfg(not(feature = "flock"))]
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

#[cfg(not(feature = "flock"))]
fn fold(table: &[F128], width: usize, challenge: F128) -> Vec<F128> {
    table
        .chunks_exact(2 * width)
        .flat_map(|pair| (0..width).map(move |j| interp(pair[j], pair[width + j], challenge)))
        .collect()
}

/// Evaluate all committed bit planes at one common instance point.
/// Uses the donor's packed-input kernels for both native layouts.
#[cfg(feature = "flock")]
fn round_values(a: &[F128], b: &[F128], width: usize) -> (F128, F128) {
    primitives::field::gf2_64x2::row_pair_dots(a, b, width)
}

#[cfg(feature = "flock")]
fn fold(table: &[F128], width: usize, challenge: F128) -> Vec<F128> {
    let mut out = Vec::with_capacity(table.len() / 2);
    for pair in table.chunks_exact(2 * width) {
        let (a, b) = pair.split_at(width);
        let (ac, at) = a.as_chunks::<4>();
        let (bc, bt) = b.as_chunks::<4>();
        for (a, b) in ac.iter().zip(bc) {
            let product =
                primitives::field::mul4([challenge; 4], std::array::from_fn(|i| a[i] + b[i]));
            out.extend((0..4).map(|i| a[i] + product[i]));
        }
        out.extend(at.iter().zip(bt).map(|(&a, &b)| interp(a, b, challenge)));
    }
    out
}

/// Contract the instance coordinate while keeping words bit packed. Each
/// 64-instance tile is transposed into byte columns and evaluated by the same
/// GFNI/byte-map linear kernel used by the compact LeanVM opening path. This
/// operation uses only F2-linear maps, so it is independent of the field basis.
#[cfg(feature = "flock")]
pub(crate) fn at_instance_words(
    inputs: &[Vec<&[primitives::field::F64]>],
    point: &[F128],
    widths: &[usize],
) -> Vec<Vec<F128>> {
    at_instance_words_with_packed(inputs, point, widths, None)
}

#[cfg(feature = "flock")]
pub(crate) fn at_instance_words_with_packed(
    inputs: &[Vec<&[primitives::field::F64]>],
    point: &[F128],
    widths: &[usize],
    packed: Option<&crate::flock::PackedWitness>,
) -> Vec<Vec<F128>> {
    at_instance_words_masked(inputs, point, widths, packed, None)
}

#[cfg(feature = "flock")]
pub(crate) fn at_instance_words_masked<T: WordAccess>(
    inputs: &[Vec<T>],
    point: &[F128],
    widths: &[usize],
    packed: Option<&crate::flock::PackedWitness>,
    word_map: Option<&[Vec<usize>]>,
) -> Vec<Vec<F128>> {
    let _span = tracing::info_span!("Witness instance contraction").entered();
    assert_eq!(inputs.len(), widths.len());
    let count = inputs.iter().map(Vec::len).max().unwrap_or(0);
    assert!(count <= 1usize << point.len());
    let maps_span = tracing::info_span!("Witness instance maps").entered();
    let mut weights = eq_table(point);
    weights.truncate(count);
    // Contract up to 1024 instances in one byte-map application. The old
    // 64-instance tiles repeatedly transposed and stored the same 64 outputs.
    // Small components keep their own map width rather than visiting padding
    // up to the largest component's height.
    let bits = inputs
        .iter()
        .map(|rows| crate::description::ceil_log(rows.len()).clamp(6, 10))
        .collect::<Vec<_>>();
    let folds = (6..=10)
        .map(|b| {
            bits.contains(&b).then(|| {
                let needed = inputs
                    .iter()
                    .zip(&bits)
                    .filter(|(_, size)| **size == b)
                    .map(|(rows, _)| rows.len())
                    .max()
                    .unwrap_or(0);
                weights[..needed]
                    .chunks(1 << b)
                    .map(|w| {
                        let mut padded = vec![F128::ZERO; 1 << b];
                        padded[..w.len()].copy_from_slice(w);
                        ColumnFold::new(&padded)
                    })
                    .collect::<Vec<_>>()
            })
        })
        .collect::<Vec<_>>();
    drop(maps_span);
    let mut output = widths
        .iter()
        .map(|&n| {
            assert!(n.is_multiple_of(64));
            vec![F128::ZERO; n]
        })
        .collect::<Vec<_>>();
    let mut jobs = output
        .iter_mut()
        .enumerate()
        .flat_map(|(c, row)| {
            row.chunks_exact_mut(64)
                .enumerate()
                .map(move |(word, out)| (c, word, out))
        })
        .collect::<Vec<_>>();
    parallel::chunks_mut(&mut jobs, 1, |_, job| {
        let (c, word, out) = &mut job[0];
        let word = word_map.map_or(*word, |m| m[*c][*word]);
        let rows = &inputs[*c];
        let b = bits[*c];
        let stripe = packed.and_then(|p| p.0[*c].as_ref());
        for (block, fold) in folds[b - 6]
            .as_ref()
            .unwrap()
            .iter()
            .take(rows.len().div_ceil(1 << b))
            .enumerate()
        {
            let begin = block << b;
            let rows = &rows[begin..rows.len().min(begin + (1 << b))];
            let stripe = stripe.map(|p| (p, begin));
            let sums = match b {
                6 => contract_word::<8, _>(rows, word, fold, stripe),
                7 => contract_word::<16, _>(rows, word, fold, stripe),
                8 => contract_word::<32, _>(rows, word, fold, stripe),
                9 => contract_word::<64, _>(rows, word, fold, stripe),
                10 => contract_word::<128, _>(rows, word, fold, stripe),
                _ => unreachable!(),
            };
            for (out, sum) in out.iter_mut().zip(sums) {
                *out += sum;
            }
        }
    });
    output
}

#[cfg(feature = "flock")]
fn contract_word<const CHUNKS: usize, T: WordAccess>(
    rows: &[T],
    word: usize,
    fold: &ColumnFold,
    stripe: Option<(&crate::flock::PackedComponent, usize)>,
) -> [F128; 64] {
    let mut cols = [[0u8; 64]; CHUNKS];
    for (byte, col) in cols.iter_mut().take(rows.len().div_ceil(8)).enumerate() {
        if let Some((stripe, begin)) = stripe {
            let first = stripe.first + begin + 8 * byte;
            let lo = stripe.byte_column(first / 8, word).expect("packed column");
            let shift = first % 8;
            if shift == 0 {
                col.copy_from_slice(lo);
            } else {
                let hi = stripe.byte_column(first / 8 + 1, word);
                for i in 0..64 {
                    col[i] = (lo[i] >> shift) | (hi.map_or(0, |h| h[i]) << (8 - shift));
                }
            }
            let remaining = (rows.len() - 8 * byte).min(8);
            let mask = ((1u16 << remaining) - 1) as u8;
            for v in col {
                *v &= mask;
            }
            continue;
        }
        let mut packed = [0u8; 64];
        for (lane, dst) in packed.as_chunks_mut::<8>().0.iter_mut().enumerate() {
            if let Some(row) = rows.get(8 * byte + lane) {
                dst.copy_from_slice(&row.word(word).0.to_le_bytes());
            }
        }
        primitives::bits::bit_transpose_64bytes(&packed, col);
    }
    let mut sums = [F128::ZERO; 64];
    fold.fold_columns(&cols, &mut sums);
    sums
}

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
    let _span = tracing::info_span!("Witness local rounds").entered();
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
                relation: Default::default(),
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

#[cfg(all(test, feature = "flock"))]
mod instance_word_tests {
    use super::*;
    use primitives::field::F64;
    #[test]
    fn tiled_word_contraction_matches_bit_scan_with_padding_and_boolean_points() {
        let counts = [0, 1, 3, 63, 64, 65, 129, 513, 1025, 2049];
        let words = counts
            .iter()
            .enumerate()
            .map(|(c, &n)| {
                (0..n)
                    .map(|i| {
                        (0..1 + c % 3)
                            .map(|w| {
                                F64((0x9e3779b97f4a7c15u64
                                    .wrapping_mul((i * 17 + w * 11 + c + 1) as u64))
                                .rotate_left((i % 64) as u32))
                            })
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let inputs = words
            .iter()
            .map(|r| r.iter().map(Vec::as_slice).collect::<Vec<_>>())
            .collect::<Vec<_>>();
        let widths = (0..counts.len())
            .map(|c| 64 * (1 + c % 3))
            .collect::<Vec<_>>();
        let vars = crate::description::ceil_log(*counts.iter().max().unwrap()) + 2;
        let packed = crate::flock::PackedWitness(
            words
                .iter()
                .enumerate()
                .map(|(c, rows)| {
                    let stride = widths[c].next_power_of_two().max(128);
                    let mut bytes = vec![0; (1 << vars) * stride / 8];
                    for (i, row) in rows.iter().enumerate() {
                        for (w, word) in row.iter().enumerate() {
                            for b in 0..64 {
                                bytes[(i / 8) * stride + 64 * w + b] |=
                                    ((word.0 >> b & 1) as u8) << (i % 8);
                            }
                        }
                    }
                    Some(crate::flock::PackedComponent {
                        bytes: std::sync::Arc::new(bytes),
                        first: 0,
                        column: 0,
                        union_bits: stride,
                    })
                })
                .collect(),
        );
        let shifted = crate::flock::PackedWitness(
            words
                .iter()
                .enumerate()
                .map(|(c, rows)| {
                    let first = 5 + 7 * c;
                    let stride = widths[c].next_power_of_two().max(128);
                    let union = 4 * stride;
                    let mut bytes = vec![255u8; (first + rows.len()).div_ceil(8).max(1) * union];
                    for (i, row) in rows.iter().enumerate() {
                        let j = first + i;
                        for (w, word) in row.iter().enumerate() {
                            for b in 0..64 {
                                let at = (j / 8) * union + stride + 64 * w + b;
                                let mask = 1u8 << (j % 8);
                                bytes[at] =
                                    (bytes[at] & !mask) | (((word.0 >> b & 1) as u8) << (j % 8));
                            }
                        }
                    }
                    Some(crate::flock::PackedComponent {
                        bytes: std::sync::Arc::new(bytes),
                        first,
                        column: stride,
                        union_bits: union,
                    })
                })
                .collect(),
        );
        let random = (0..vars)
            .map(|i| F128::new((19 * i + 13) as u64, (23 * i + 7) as u64))
            .collect::<Vec<_>>();
        for point in [vec![F128::ZERO; vars], vec![F128::ONE; vars], random] {
            let got = at_instance_words(&inputs, &point, &widths);
            assert_eq!(
                got,
                at_instance_words_with_packed(&inputs, &point, &widths, Some(&shifted))
            );
            assert_eq!(
                got,
                at_instance_words_with_packed(&inputs, &point, &widths, Some(&packed))
            );
            for (c, rows) in words.iter().enumerate() {
                let mut want = vec![F128::ZERO; widths[c]];
                for (i, row) in rows.iter().enumerate() {
                    let weight = crate::prover::eq_index(&point, i);
                    for (bit, out) in want.iter_mut().enumerate() {
                        if row[bit / 64].0 >> (bit % 64) & 1 == 1 {
                            *out += weight;
                        }
                    }
                }
                assert_eq!(got[c], want, "component {c}");
            }
        }
        assert!(at_instance_words(&[], &[], &[]).is_empty());
    }
}
