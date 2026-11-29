// SPDX-License-Identifier: MIT OR Apache-2.0
//! LeanVM experimental open.rs, on component input views rather than Keccak round states.
use super::witness::PackedInputs;
use super::{BLOCK_WORDS, Claim};
use crate::claims::SliceClaim;
use crate::description::Layout;
use crate::prover::{ProverState, scalar};
use donor::__generic::dot;
use primitives::bit_fold::{BLOCK as ROWS, BitFold};
use primitives::field::{F128, F128Unreduced};
use primitives::multilinear::{eq_table, interp, poly_eval};
use std::sync::Arc;
struct PackFold {
    run_vars: usize,
    runs: Vec<F128>,
    fold: BitFold,
}
impl PackFold {
    fn new(point: &[F128]) -> Self {
        let _span = tracing::info_span!("Opening maps").entered();
        let run_vars = (point.len() - 5).min(3);
        let (low, runs) = (
            eq_table(&point[..5 + run_vars]),
            eq_table(&point[5 + run_vars..]),
        );
        // Bit `w` of byte `4 * block + p` of a row is pack `p + 4 * w` of the run's block. A run has
        // eight blocks but at small batches, and the bytes past it weigh nothing.
        let weights: Vec<F128> = (0..8 * 32)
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
            runs,
            fold,
        }
    }
}

fn fold_packs(witness: &dyn PackedInputs, common: &PackFold) -> Vec<F128> {
    let _span = tracing::info_span!("Opening fold").entered();
    let slots = witness.input_bits() / 64;
    let written = witness.written();
    let PackFold {
        run_vars,
        runs,
        fold,
    } = common;
    let run_vars = *run_vars;
    // A task per four positions `j ..` of a lane, row `16 * dz + i` being instance `i` of a pack
    // at `j + dz`.
    let positions: Vec<[F128; ROWS]> = parallel::map_collect(16 * slots, |task| {
        let lane = task / 16;
        let j = 64 * lane + 4 * (task % 16);
        let mut acc = [F128Unreduced::ZERO; ROWS];
        for (run, &scale) in runs
            .iter()
            .enumerate()
            .take(written.div_ceil(1 << run_vars))
        {
            let mut cols = [[0u8; ROWS]; 32];
            for block in 0..(1 << run_vars).min(written - (run << run_vars)) {
                for dz in 0..4 {
                    let words = *super::words(witness.input((run << run_vars) + block), j + dz);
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
            for (acc, sum) in acc.iter_mut().zip(sums) {
                *acc ^= scale.mul_unreduced(sum);
            }
        }
        std::array::from_fn(|r| acc[r].reduce())
    });
    let mut out = vec![F128::ZERO; 16 * 64 * slots];
    for (task, sums) in positions.iter().enumerate() {
        let (lane, z) = (task / 16, 4 * (task % 16));
        for (r, &sum) in sums.iter().enumerate() {
            out[(r % 16 + 16 * lane) * 64 + z + r / 16] = sum;
        }
    }
    out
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

/// Bind the leading variable of `scale * sum of a * b` in every round, down to one row of `a`.
fn prove_rounds(
    ps: &mut ProverState,
    mut a: Vec<F128>,
    mut b: Vec<F128>,
    width: usize,
    scale: F128,
    value: &mut F128,
) -> (Vec<F128>, Vec<F128>, Vec<F128>) {
    let mut point = Vec::new();
    while a.len() > width {
        let (zero, infinity) = round_values(&a, &b, width);
        let (zero, infinity) = (scale * zero, scale * infinity);
        let coeffs = [zero, *value + infinity, infinity];
        ps.add_round_poly(&coeffs, false);
        let challenge = ps.sample();
        *value = poly_eval(&coeffs, challenge);
        point.push(challenge);
        a = fold(&a, width, challenge);
        b = fold(&b, width, challenge);
    }
    (a, b, point)
}

pub struct Prepared {
    folded: Vec<Vec<F128>>,
    per_instance: Vec<F128>,
}
impl Prepared {
    pub fn value(&self, mu: &[F128; 16]) -> F128 {
        dot(&self.per_instance, mu)
    }
}

pub fn prepare(inputs: &[Arc<dyn PackedInputs>], claim: &Claim) -> Prepared {
    let common = PackFold::new(&claim.point);
    let folded = inputs
        .iter()
        .map(|input| fold_packs(input.as_ref(), &common))
        .collect::<Vec<_>>();
    let per_instance = (0..16)
        .map(|i| {
            folded
                .iter()
                .zip(&claim.weights)
                .map(|(folded, weights)| {
                    (0..weights.len() / 64)
                        .map(|slot| {
                            dot(
                                &folded[(i + 16 * slot) * 64..][..64],
                                &weights[slot * 64..][..64],
                            )
                        })
                        .sum::<F128>()
                })
                .sum()
        })
        .collect();
    Prepared {
        folded,
        per_instance,
    }
}

pub fn prove(
    ps: &mut ProverState,
    inputs: &[Arc<dyn PackedInputs>],
    claim: &Claim,
    layout: &Layout,
) -> SliceClaim {
    prove_prepared(ps, prepare(inputs, claim), claim, layout)
}

pub fn prove_prepared(
    ps: &mut ProverState,
    prepared: Prepared,
    claim: &Claim,
    layout: &Layout,
) -> SliceClaim {
    let _span = tracing::info_span!("Opening SC").entered();
    let Prepared {
        folded,
        per_instance,
    } = prepared;
    let mut value = claim.value;
    let (_, mu, low) = prove_rounds(
        ps,
        per_instance,
        claim.mu.to_vec(),
        1,
        F128::ONE,
        &mut value,
    );
    let low_eq = eq_table(&low);
    let mut a = folded
        .iter()
        .zip(&claim.weights)
        .map(|(folded, weights)| {
            let mut at_instance = vec![F128::ZERO; weights.len()];
            for (slot, out) in at_instance.as_chunks_mut::<64>().0.iter_mut().enumerate() {
                for i in 0..16 {
                    for z in 0..64 {
                        out[z] += low_eq[i] * folded[(i + 16 * slot) * 64 + z];
                    }
                }
            }
            at_instance
        })
        .collect::<Vec<_>>();
    let mut b = claim.weights.clone();
    let mut point = Vec::new();
    let word_vars = layout.x - 6;
    for _ in 0..word_vars {
        let mut values = (F128::ZERO, F128::ZERO);
        for (a, b) in a.iter_mut().zip(&mut b) {
            // The donor's local-table prefix padding, one zero row for an odd final pair.
            if (a.len() / 64) % 2 == 1 {
                a.extend_from_slice(&[F128::ZERO; 64]);
                b.extend_from_slice(&[F128::ZERO; 64]);
            }
            let message = round_values(a, b, 64);
            values.0 += message.0;
            values.1 += message.1;
        }
        let coeffs = [mu[0] * values.0, value + mu[0] * values.1, mu[0] * values.1];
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
        let coeffs = [mu[0] * zero, value + mu[0] * infinity, mu[0] * infinity];
        ps.add_round_poly(&coeffs, false);
        let r = ps.sample();
        value = poly_eval(&coeffs, r);
        point.push(r);
        a = fold(&a, 64, r);
        b = fold(&b, 64, r);
    }
    let values: [F128; 64] = a.try_into().unwrap();
    ps.add_scalars(&values);
    let point = [&point[..word_vars], &low, &claim.point, &point[word_vars..]].concat();
    SliceClaim {
        point: point.into_iter().map(scalar).collect(),
        values: values.map(scalar),
    }
}
