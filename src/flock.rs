//! Optimized Flock checks sharing A with the native RCS and PCS reductions.

mod witness;

use bincode::Options;
use flock_core::challenger::{Challenger, FsChallenger};
use flock_core::field::F128;
use flock_core::lincheck::{
    self, LincheckGrinding, LincheckProof, QuirkyPoint, SkipPoint, SparseMatrixCircuit,
};
use flock_core::r1cs::SparseBinaryMatrix;
use flock_core::zerocheck::{self, ZerocheckGrinding, ZerocheckProof};
use serde::{Deserialize, Serialize};

use crate::description::{AffineBit, Component, Layout};
use crate::witness_claim::WitnessClaim;
use crate::{E, Error, Program, Result, Statement};

struct Matrices {
    a: SparseBinaryMatrix,
    b: SparseBinaryMatrix,
    constant: usize,
    k_log: usize,
    m: usize,
}

fn identity(row: &AffineBit, index: usize) -> bool {
    !row.constant && row.terms == [index as u32]
}

impl Matrices {
    fn new(component: &Component, count: usize) -> Result<Self> {
        let bits = component.witness_words as usize * 64;
        crate::error::require(
            component.initial.len() == bits
                && component
                    .initial
                    .iter()
                    .enumerate()
                    .all(|(i, row)| identity(row, i))
                && component.layers.len() == 1,
            "Flock flat component",
        )?;
        let layer = &component.layers[0];
        crate::error::require(
            layer.left.len() == bits
                && layer
                    .add
                    .iter()
                    .enumerate()
                    .all(|(i, row)| identity(row, i))
                && component.residual.len() == bits
                && component
                    .residual
                    .iter()
                    .enumerate()
                    .all(|(i, row)| identity(row, i)),
            "Flock identity C",
        )?;
        let constant = layer
            .left
            .iter()
            .zip(&layer.right)
            .position(|(a, b)| a.constant && a.terms.is_empty() && b.constant && b.terms.is_empty())
            .ok_or(Error::Reduction("Flock constant-one wire"))?;
        let k = bits.next_power_of_two().max(128);
        let k_log = k.ilog2() as usize;
        let n_log = count.next_power_of_two().ilog2() as usize;
        let m = (k_log + n_log.max(3)).max(zerocheck::K_SKIP + 7);
        let matrix = |rows: &[AffineBit]| {
            let mut indices = rows
                .iter()
                .map(|row| {
                    let mut terms = row.terms.iter().map(|&i| i as usize).collect::<Vec<_>>();
                    if row.constant {
                        terms.push(constant);
                    }
                    terms
                })
                .collect::<Vec<_>>();
            indices.resize_with(k, Vec::new);
            SparseBinaryMatrix::new(k, k, indices)
        };
        Ok(Self {
            a: matrix(&layer.left),
            b: matrix(&layer.right),
            constant,
            k_log,
            m,
        })
    }

    fn circuit(&self) -> SparseMatrixCircuit<'_> {
        SparseMatrixCircuit::new(&self.a, &self.b).with_const_pin(Some(self.constant))
    }

    fn point(&self, skip: SkipPoint, rest: &[F128]) -> QuirkyPoint {
        let (inner, outer) = rest.split_at(self.k_log - zerocheck::K_SKIP);
        QuirkyPoint {
            z_skip: skip,
            x_inner_rest: inner.to_vec(),
            x_outer: outer.to_vec(),
        }
    }

    fn proof_limit(&self) -> u64 {
        // The two proofs contain O(log(domain)) scalars and a 64-scalar skip vector.
        4096 + 1024 * self.m as u64
    }
}

#[derive(Serialize, Deserialize)]
struct CheckProof {
    zero: ZerocheckProof,
    linear: LincheckProof,
}

fn challenger(seed: E, component: usize) -> FsChallenger {
    let mut challenger = FsChallenger::new(b"zoltraak/flock/checks/v1");
    challenger.observe_f128(F128::new(seed.c0, seed.c1));
    challenger.observe_f128(F128::new(component as u64, 0));
    challenger
}

fn codec(limit: u64) -> impl Options {
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(limit)
        .reject_trailing_bytes()
}

#[cfg(feature = "prover")]
fn write_proof(transcript: &mut crate::prover::ProverState, proof: &CheckProof) -> Result<()> {
    let bytes = codec(u64::MAX)
        .serialize(proof)
        .map_err(|_| Error::Reduction("Flock proof encoding"))?;
    transcript.add_scalar(primitives::field::F128::new(bytes.len() as u64, 0));
    for chunk in bytes.chunks(8) {
        let mut word = [0; 8];
        word[..chunk.len()].copy_from_slice(chunk);
        transcript.add_scalar(primitives::field::F128::new(u64::from_le_bytes(word), 0));
    }
    Ok(())
}

fn read_proof(
    transcript: &mut crate::transcript::ProofTranscript,
    limit: u64,
) -> Result<CheckProof> {
    let length = transcript.next_scalar()?;
    crate::error::require(length.c1 == 0 && length.c0 <= limit, "Flock proof length")?;
    let length = length.c0 as usize;
    let mut bytes = Vec::with_capacity(length);
    for offset in (0..length).step_by(8) {
        let value = transcript.next_scalar()?;
        crate::error::require(value.c1 == 0, "Flock proof word")?;
        let word = value.c0.to_le_bytes();
        let used = (length - offset).min(8);
        crate::error::require(word[used..].iter().all(|&b| b == 0), "Flock proof padding")?;
        bytes.extend_from_slice(&word[..used]);
    }
    codec(limit)
        .deserialize(&bytes)
        .map_err(|_| Error::Reduction("Flock proof encoding"))
}

#[cfg(feature = "prover")]
pub(crate) fn prove(
    transcript: &mut crate::prover::ProverState,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    execution: &crate::prover::Execution,
) -> Result<Vec<WitnessClaim<primitives::field::F128>>> {
    let _span = tracing::info_span!("Flock checks").entered();
    let mut claims = Vec::new();
    for (index, (component, &count)) in program.components.iter().zip(&statement.counts).enumerate()
    {
        if count == 0 {
            continue;
        }
        let matrices = Matrices::new(component, count as usize)?;
        let k = 1usize << matrices.k_log;
        let mut packed = vec![F128::ZERO; 1usize << (matrices.m - 7)];
        let witnesses = &execution.components[index].instances;
        for (instance, witness) in witnesses.iter().enumerate() {
            for (word, value) in witness.words().iter().enumerate() {
                let slot = instance * (k / 128) + word / 2;
                if word % 2 == 0 {
                    packed[slot].lo = value.0;
                } else {
                    packed[slot].hi = value.0;
                }
            }
        }
        for instance in witnesses.len()..(1usize << (matrices.m - matrices.k_log)) {
            let (head, tail) = packed.split_at_mut(instance * (k / 128));
            tail[..k / 128].copy_from_slice(&head[..k / 128]);
        }
        let bytes = |values: &[F128]| {
            values
                .iter()
                .flat_map(|value| {
                    value
                        .lo
                        .to_le_bytes()
                        .into_iter()
                        .chain(value.hi.to_le_bytes())
                })
                .collect::<Vec<_>>()
        };
        let z = bytes(&packed);
        let a = bytes(&flock_core::r1cs::apply_block_diag_packed(
            &matrices.a,
            &packed,
            matrices.m,
            matrices.k_log,
        ));
        let b = bytes(&flock_core::r1cs::apply_block_diag_packed(
            &matrices.b,
            &packed,
            matrices.m,
            matrices.k_log,
        ));
        let mut challenger = challenger(crate::prover::scalar(transcript.sample()), index);
        let (zero, zero_claim) = zerocheck::prove_packed_with_grinding(
            &a,
            &b,
            &z,
            matrices.m,
            ZerocheckGrinding::per_challenge_128(),
            &mut challenger,
        );
        let ab_point = matrices.point(SkipPoint::Phi8(zero_claim.z), &zero_claim.mlv_challenges);
        let (linear, linear_claim) = lincheck::prove_with_grinding(
            &lincheck::pack_z_lincheck_from_packed(&packed, matrices.m, matrices.k_log),
            matrices.m,
            matrices.k_log,
            6,
            &matrices.circuit(),
            &ab_point,
            LincheckGrinding::per_challenge_128(),
            &mut challenger,
        );
        write_proof(transcript, &CheckProof { zero, linear })?;
        let point = QuirkyPoint {
            z_skip: linear_claim.r_inner_skip,
            x_inner_rest: linear_claim.r_inner_rest,
            x_outer: ab_point.x_outer,
        };
        claims.extend(witness::prove(
            transcript,
            layout,
            index,
            &point,
            linear_claim.w,
            witnesses,
        )?);
        let point = matrices.point(SkipPoint::Phi8(zero_claim.z), &zero_claim.r_rest);
        claims.extend(witness::prove(
            transcript,
            layout,
            index,
            &point,
            zero_claim.c_eval,
            witnesses,
        )?);
    }
    for claim in &mut claims {
        claim.weights.truncate(program.components.len());
        claim.instances.truncate(program.components.len());
    }
    Ok(claims)
}

pub(crate) fn verify(
    transcript: &mut crate::transcript::ProofTranscript,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
) -> Result<Vec<WitnessClaim<E>>> {
    let mut claims = Vec::new();
    for (index, (component, &count)) in program.components.iter().zip(&statement.counts).enumerate()
    {
        if count == 0 {
            continue;
        }
        let matrices = Matrices::new(component, count as usize)?;
        let mut challenger = challenger(transcript.sample(), index);
        let proof = read_proof(transcript, matrices.proof_limit())?;
        let zero = zerocheck::verify_with_grinding(
            matrices.m,
            &proof.zero,
            ZerocheckGrinding::per_challenge_128(),
            &mut challenger,
        )
        .map_err(|_| Error::Reduction("Flock zerocheck"))?;
        let ab_point = matrices.point(SkipPoint::Phi8(zero.z), &zero.mlv_challenges);
        let linear = lincheck::verify_with_grinding(
            matrices.m,
            matrices.k_log,
            6,
            &matrices.circuit(),
            &ab_point,
            zero.a_eval,
            zero.b_eval,
            &proof.linear,
            LincheckGrinding::per_challenge_128(),
            &mut challenger,
        )
        .map_err(|_| Error::Reduction("Flock lincheck"))?;
        let point = QuirkyPoint {
            z_skip: linear.r_inner_skip,
            x_inner_rest: linear.r_inner_rest,
            x_outer: ab_point.x_outer,
        };
        claims.extend(witness::verify(
            transcript,
            layout,
            index,
            count as usize,
            component.witness_words as usize,
            &point,
            linear.w,
        )?);
        let point = matrices.point(SkipPoint::Phi8(zero.z), &zero.r_rest);
        claims.extend(witness::verify(
            transcript,
            layout,
            index,
            count as usize,
            component.witness_words as usize,
            &point,
            zero.c_eval,
        )?);
    }
    for claim in &mut claims {
        claim.weights.truncate(program.components.len());
        claim.instances.truncate(program.components.len());
    }
    Ok(claims)
}
