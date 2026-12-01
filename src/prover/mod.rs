//! Generic provers over the imported field, transcript and reduction kernels.

mod binding;
mod bit_linear;
pub mod gkr;
mod jagged;
pub mod padded;
mod product;
mod ring_switch;
pub mod sumcheck;
pub mod witness;

use crate::{Program, Proof, Result, Statement};
use primitives::field::{F64, F128};
pub use primitives::transcript::ProverState;
pub use witness::{CompiledProgram, ComponentWitness, Execution};

pub(crate) fn native(x: crate::E) -> F128 {
    F128::new(x.c0, x.c1)
}
pub(crate) fn scalar(x: F128) -> crate::E {
    crate::E::new(x.c0, x.c1)
}
pub(crate) fn native_point(p: &[crate::E]) -> Vec<F128> {
    p.iter().copied().map(native).collect()
}
pub(crate) fn eq_index(p: &[F128], i: usize) -> F128 {
    p.iter().enumerate().fold(F128::ONE, |v, (b, &r)| {
        v * if i >> b & 1 == 1 { r } else { F128::ONE + r }
    })
}

pub fn prove(program: &Program, statement: &Statement, execution: &mut Execution) -> Result<Proof> {
    let _span = tracing::info_span!("Prove RCS").entered();
    let layout = execution.compiled().layout(statement)?;
    execution.check_shape(program, statement)?;
    #[cfg(not(feature = "flock"))]
    execution.prepare(program, &layout);
    let mut ps = tracing::info_span!("Bind statement").in_scope(|| {
        Ok::<_, crate::Error>(ProverState::new(
            crate::description::proof_domain(execution.compiled.domain()).words(),
            statement.digest()?.words(),
        ))
    })?;
    let mut stack: Vec<F64> =
        tracing::info_span!("Flatten witness").in_scope(|| execution.flatten(&layout));
    let lane = 1usize << (layout.stack_log - leanvm_verifier::INITIAL_FOLDING_FACTOR);
    stack.resize(stack.len().next_multiple_of(lane), F64::ZERO);
    let (commitment, committed) = tracing::info_span!("Commitment").in_scope(|| {
        pcs::whir::commit(
            &stack,
            layout.stack_log,
            leanvm_verifier::INITIAL_FOLDING_FACTOR,
            statement.log_inv_rate as usize,
        )
    });
    ps.add_root(&commitment.root);
    let ood = tracing::info_span!("OOD")
        .in_scope(|| pcs::ood::ood_sample(&mut ps, &stack, layout.stack_log));
    let boundary = product::write_boundary(&mut ps, statement, execution)?;
    let permutation = tracing::info_span!("Grand product")
        .in_scope(|| product::prove(&mut ps, program, statement, &layout, execution, &boundary));
    let selection = tracing::info_span!("Tuple transpose").in_scope(|| {
        let lambda = ps.sample();
        let native = crate::verifier::product::SelectionClaims {
            point: native_point(&permutation.point),
            values: permutation.values.map(native),
            gamma: native_point(&permutation.gamma),
        };
        crate::verifier::linear::selection_form(
            program,
            &statement.counts,
            &layout,
            &native,
            lambda,
            F128::ONE,
            |v| F128::from(F64(v)),
        )
    });
    let claims = vec![binding::Pending::new(selection)];
    #[cfg(not(feature = "flock"))]
    let mut claims = claims;
    #[cfg(not(feature = "flock"))]
    claims.extend(
        tracing::info_span!("Boolean GKR")
            .in_scope(|| gkr::reduce(&mut ps, program, statement, &layout, execution)),
    );
    #[cfg(feature = "flock")]
    let flock_claims = crate::flock::prove(&mut ps, program, statement, execution)?;
    let bits = tracing::info_span!("Witness binding")
        .in_scope(|| binding::prove(&mut ps, execution, claims, &layout));
    #[cfg(not(feature = "flock"))]
    let packed = tracing::info_span!("Witness ring switch")
        .in_scope(|| ring_switch::prove(&mut ps, &layout, execution, &bits));
    #[cfg(feature = "flock")]
    let packed = tracing::info_span!("Witness ring switch")
        .in_scope(|| ring_switch::prove_batch(&mut ps, &layout, execution, &bits, &flock_claims))?;
    let dense = tracing::info_span!("Jagged")
        .in_scope(|| jagged::prove(&mut ps, program, statement, &layout, &stack, &packed));
    let config =
        pcs::whir::config_for_rate(layout.stack_log, statement.log_inv_rate as usize).unwrap();
    tracing::info_span!("PCS opening").in_scope(|| {
        pcs::stack_open::open_batch_mixed_whir_stacked(
            &mut ps,
            layout.stack_log,
            stack,
            committed,
            &config,
            &[
                pcs::stack_open::StackClaim::Point {
                    offset: 0,
                    low_point: native_point(&dense.point),
                    value: native(dense.value),
                },
                ood,
            ],
            &pcs::stack_open::RingSwitchOpen {
                offset: 0,
                claims: Vec::new(),
            },
        )
    });
    Ok(ps.into_proof())
}
