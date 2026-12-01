//! Optimized Flock checks sharing A with the native RCS and PCS reductions.

#[cfg(feature = "prover")]
mod packed;
mod witness;

use bincode::Options;
use flock_core::challenger::{Challenger, FsChallenger};
use flock_core::field::F128;
use flock_core::lincheck::{
    self, LincheckCircuit, LincheckGrinding, LincheckProof, QuirkyPoint, SkipPoint,
};
use flock_core::zerocheck::{self, ZerocheckGrinding, ZerocheckProof};
use serde::{Deserialize, Serialize};

use crate::description::{AffineBit, Component, Layout};
use crate::witness_claim::WitnessClaim;
use crate::{E, Error, Program, Result, Statement};

struct Checks {
    constant: usize,
    k_log: usize,
}

/// Count-independent dimensions and constant-wire locations, prepared once per program.
pub(crate) struct PreparedChecks {
    checks: Vec<std::result::Result<Checks, &'static str>>,
}

impl PreparedChecks {
    pub(crate) fn new(program: &Program) -> Self {
        Self {
            checks: program.components.iter().map(Checks::new).collect(),
        }
    }

    fn component(&self, index: usize) -> Result<&Checks> {
        self.checks[index]
            .as_ref()
            .map_err(|&name| Error::Reduction(name))
    }
}

fn require(ok: bool, name: &'static str) -> std::result::Result<(), &'static str> {
    if ok { Ok(()) } else { Err(name) }
}

fn identity(row: &AffineBit, index: usize) -> bool {
    !row.constant && row.terms == [index as u32]
}

impl Checks {
    fn new(component: &Component) -> std::result::Result<Self, &'static str> {
        let bits = component.witness_words as usize * 64;
        require(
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
        require(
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
            .ok_or("Flock constant-one wire")?;
        let k = bits.next_power_of_two().max(128);
        let k_log = k.ilog2() as usize;
        Ok(Self { constant, k_log })
    }

    fn circuit<'a>(&self, component: &'a Component) -> ComponentCircuit<'a> {
        ComponentCircuit {
            layer: &component.layers[0],
            constant: self.constant,
            k: 1 << self.k_log,
        }
    }

    fn point(&self, skip: SkipPoint, rest: &[F128]) -> QuirkyPoint {
        let (inner, outer) = rest.split_at(self.k_log - zerocheck::K_SKIP);
        QuirkyPoint {
            z_skip: skip,
            x_inner_rest: inner.to_vec(),
            x_outer: outer.to_vec(),
        }
    }

    fn m(&self, count: usize) -> usize {
        let n_log = count.next_power_of_two().ilog2() as usize;
        (self.k_log + n_log.max(3)).max(zerocheck::K_SKIP + 7)
    }

    fn proof_limit(&self, m: usize) -> u64 {
        // The two proofs contain O(log(domain)) scalars and a 64-scalar skip vector.
        4096 + 1024 * m as u64
    }
}

/// Lincheck reads the component's existing wiring, with no copied matrices.
struct ComponentCircuit<'a> {
    layer: &'a crate::description::Layer,
    constant: usize,
    k: usize,
}

impl ComponentCircuit<'_> {
    fn scatter(&self, rows: &[AffineBit], weights: &[F128], scale: F128, out: &mut [F128]) {
        for (row, &weight) in rows.iter().zip(weights) {
            if weight == F128::ZERO {
                continue;
            }
            let weight = if scale == F128::ONE {
                weight
            } else {
                scale * weight
            };
            for &column in &row.terms {
                out[column as usize] += weight;
            }
            if row.constant {
                out[self.constant] += weight;
            }
        }
    }
}

impl LincheckCircuit for ComponentCircuit<'_> {
    fn n_cols(&self) -> usize {
        self.k
    }
    fn fold_alpha_batched(&self, alpha: F128, weights: &[F128]) -> Vec<F128> {
        let mut out = vec![F128::ZERO; self.k];
        self.scatter(&self.layer.left, weights, alpha, &mut out);
        self.scatter(&self.layer.right, weights, F128::ONE, &mut out);
        out
    }
    fn fold_split(&self, weights: &[F128]) -> (Vec<F128>, Vec<F128>) {
        let mut a = vec![F128::ZERO; self.k];
        let mut b = vec![F128::ZERO; self.k];
        self.scatter(&self.layer.left, weights, F128::ONE, &mut a);
        self.scatter(&self.layer.right, weights, F128::ONE, &mut b);
        (a, b)
    }
    fn const_pin_col(&self) -> Option<usize> {
        Some(self.constant)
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
    for (index, &count) in statement.counts.iter().enumerate() {
        if count == 0 {
            continue;
        }
        let checks = execution.compiled().flock_checks().component(index)?;
        let m = checks.m(count as usize);
        let witnesses = &execution.components[index].instances;
        let packed::Inputs { a, b, z, linear } =
            packed::generate(&program.components[index], checks, m, witnesses);
        let mut challenger = challenger(crate::prover::scalar(transcript.sample()), index);
        let (zero, zero_claim) = zerocheck::prove_packed_with_grinding(
            &a,
            &b,
            &z,
            m,
            ZerocheckGrinding::per_challenge_128(),
            &mut challenger,
        );
        let ab_point = checks.point(SkipPoint::Phi8(zero_claim.z), &zero_claim.mlv_challenges);
        let (linear, linear_claim) = lincheck::prove_with_grinding(
            &linear,
            m,
            checks.k_log,
            6,
            &checks.circuit(&program.components[index]),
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
        let point = checks.point(SkipPoint::Phi8(zero_claim.z), &zero_claim.r_rest);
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
    prepared: &PreparedChecks,
) -> Result<Vec<WitnessClaim<E>>> {
    let mut claims = Vec::new();
    for (index, (component, &count)) in program.components.iter().zip(&statement.counts).enumerate()
    {
        if count == 0 {
            continue;
        }
        let checks = prepared.component(index)?;
        let m = checks.m(count as usize);
        let mut challenger = challenger(transcript.sample(), index);
        let proof = read_proof(transcript, checks.proof_limit(m))?;
        let zero = zerocheck::verify_with_grinding(
            m,
            &proof.zero,
            ZerocheckGrinding::per_challenge_128(),
            &mut challenger,
        )
        .map_err(|_| Error::Reduction("Flock zerocheck"))?;
        let ab_point = checks.point(SkipPoint::Phi8(zero.z), &zero.mlv_challenges);
        let linear = lincheck::verify_with_grinding(
            m,
            checks.k_log,
            6,
            &checks.circuit(component),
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
        let point = checks.point(SkipPoint::Phi8(zero.z), &zero.r_rest);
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
