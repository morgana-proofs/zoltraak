// SPDX-License-Identifier: MIT OR Apache-2.0
//! Open the paired Keccak traces at their common pack point.
use super::Cache;
use primitives::{
    bit_fold::{BLOCK as ROWS, BitFold},
    field::{F128, F128Unreduced, mul_unreduced4},
    multilinear::eq_table,
};
const BLOCK_WORDS: usize = 8;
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
    fn position(&self, input: &Cache, runs: &[F128], j: usize) -> [F128; ROWS] {
        match self.chunks {
            8 => fold_position::<8>(input, self, runs, j),
            16 => fold_position::<16>(input, self, runs, j),
            32 => fold_position::<32>(input, self, runs, j),
            _ => unreachable!(),
        }
    }
}

fn fold_position<const CHUNKS: usize>(
    witness: &Cache,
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
                let input = witness.state(0, (run << run_vars) + block);
                let words = *crate::kernels::packed::words(input, j + dz);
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

/// Byte `b` of word `x` at `8 * x + b`.
fn le_bytes(words: &[u64; BLOCK_WORDS]) -> [u8; 64] {
    let mut bytes = [0u8; 64];
    for (bytes, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(words) {
        *bytes = word.to_le_bytes();
    }
    bytes
}
/// Fold the high pack point, retaining the sixteen low values of each wire.
pub(crate) fn at_packs(input: &Cache, point: &[F128]) -> Vec<[F128; 16]> {
    let mut physical = point.to_vec();
    physical.resize(point.len().max(5), F128::ZERO);
    let vars = crate::verifier::shape::log(input.written() as u64).min(3);
    let fold = PackFold::new(&physical, vars);
    let runs =
        crate::kernels::packed::eq_prefix(&fold.high_point, input.written().div_ceil(1 << vars));
    let mut rows = vec![[F128::ZERO; 16]; leanvm_verifier::keccak::BITS];
    parallel::chunks_mut(&mut rows, 4, |i, dst| {
        let values = fold.position(input, &runs, 4 * i);
        dst.copy_from_slice(&values.as_chunks::<16>().0[..dst.len()]);
    });
    rows
}
