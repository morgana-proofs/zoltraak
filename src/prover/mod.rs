//! Generic provers over the imported field, transcript and reduction kernels.

pub mod gkr;
mod jagged;
mod linear;
pub mod padded;
mod product;
pub mod sumcheck;
#[cfg(feature = "validation")]
pub mod validation;
pub mod witness;

use crate::claims::LinearClaim;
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
    let layout = program.layout(statement)?;
    execution.check_shape(program, statement)?;
    execution.prepare(program, &layout);
    let mut ps = tracing::info_span!("Bind statement").in_scope(|| {
        Ok::<_, crate::Error>(ProverState::new(
            execution.compiled.digest().words(),
            statement.digest()?.words(),
        ))
    })?;
    let mut stack: Vec<F64> =
        tracing::info_span!("Flatten witness").in_scope(|| execution.flatten());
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
    let selection = tracing::info_span!("Selection").in_scope(|| {
        linear::prove_selection(
            &mut ps,
            program,
            statement,
            &layout,
            execution,
            &permutation,
        )
    });
    let bits = tracing::info_span!("Boolean GKR")
        .in_scope(|| gkr::prove(&mut ps, program, statement, &layout, execution));
    let mut claims: Vec<LinearClaim> = vec![selection];
    let ring_switch_span = tracing::info_span!("Ring switch").entered();
    for bits in &bits {
        claims.push(jagged::ring_switch(&mut ps, &layout, bits));
    }
    drop(ring_switch_span);
    let dense = tracing::info_span!("Jagged")
        .in_scope(|| jagged::prove(&mut ps, program, statement, &layout, &stack, &claims));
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
