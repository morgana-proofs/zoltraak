//! Generic provers over the imported field, transcript and reduction kernels.

mod binding;
mod bit_linear;
pub mod gkr;
#[cfg(not(feature = "flock"))]
mod jagged;
pub mod padded;
#[cfg(feature = "flock")]
mod port_words;
mod product;
#[cfg(any(not(feature = "flock"), test))]
mod ring_switch;
pub mod sumcheck;
pub mod witness;
pub mod word_view;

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
    let layout = tracing::info_span!("RCS layout").in_scope(|| {
        execution.check_shape(program, statement)?;
        execution.compiled().layout(statement)
    })?;
    #[cfg(not(feature = "flock"))]
    execution.prepare(program, &layout);
    let mut ps = tracing::info_span!("Bind statement").in_scope(|| {
        Ok::<_, crate::Error>(ProverState::new(
            crate::description::proof_domain(execution.compiled.domain()).words(),
            statement.digest()?.words(),
        ))
    })?;
    #[cfg(not(feature = "flock"))]
    let mut stack: Vec<F64> =
        tracing::info_span!("Flatten witness").in_scope(|| execution.flatten(&layout));
    #[cfg(not(feature = "flock"))]
    let lane = 1usize << (layout.stack_log - leanvm_verifier::INITIAL_FOLDING_FACTOR);
    #[cfg(not(feature = "flock"))]
    stack.resize(stack.len().next_multiple_of(lane), F64::ZERO);
    #[cfg(feature = "flock")]
    let stack = tracing::info_span!("Flatten witness").in_scope(|| {
        let lane = 1usize << (layout.stack_log - leanvm_verifier::INITIAL_FOLDING_FACTOR);
        let padded = layout.words.next_multiple_of(lane);
        if let Some(shared) = execution.committed_stack(&statement.counts, padded) {
            pcs::witness_stack::WitnessStack::Shared(shared)
        } else {
            let mut stack = execution.flatten(&layout);
            stack.resize(padded, F64::ZERO);
            pcs::witness_stack::WitnessStack::Owned(stack)
        }
    });
    let (commitment, committed) = tracing::info_span!("Commitment").in_scope(|| {
        pcs::whir::commit(
            &stack,
            layout.stack_log,
            leanvm_verifier::INITIAL_FOLDING_FACTOR,
            statement.log_inv_rate as usize,
        )
    });
    ps.add_root(&commitment.root);
    let ood = tracing::info_span!("Initial OOD")
        .in_scope(|| pcs::ood::ood_sample(&mut ps, &stack, layout.stack_log));
    let boundary = product::write_boundary(&mut ps, statement, execution)?;
    let product_result = tracing::info_span!("Grand product")
        .in_scope(|| product::prove(&mut ps, program, statement, &layout, execution, &boundary));
    #[cfg(feature = "flock")]
    let (permutation, leaves) = product_result;
    #[cfg(not(feature = "flock"))]
    let permutation = product_result;
    #[cfg(feature = "flock")]
    let ports = tracing::info_span!("RCS port layout")
        .in_scope(|| crate::flock::reduction::PortLayout::new(program, &layout));
    let selection = tracing::info_span!("Tuple transpose").in_scope(|| {
        let lambda = ps.sample();
        let native = crate::verifier::product::SelectionClaims {
            point: native_point(&permutation.point),
            values: permutation.values.map(native),
            gamma: native_point(&permutation.gamma),
        };
        #[cfg(not(feature = "flock"))]
        let claim = crate::verifier::linear::selection_form(
            program,
            &statement.counts,
            &layout,
            &native,
            lambda,
            F128::ONE,
            |v| F128::from(F64(v)),
        );
        #[cfg(feature = "flock")]
        let claim = crate::verifier::linear::selection_form_ports(
            program,
            &statement.counts,
            &layout,
            &ports,
            &native,
            lambda,
            F128::ONE,
            |v| F128::from(F64(v)),
        );
        #[cfg(feature = "flock")]
        return binding::Pending {
            claim,
            projected: Some(leaves.project(&layout, &statement.counts, &native.point, lambda)),
        };
        #[cfg(not(feature = "flock"))]
        binding::Pending::new(claim)
    });
    #[allow(unused_mut)]
    let mut claims = vec![selection];
    #[cfg(not(feature = "flock"))]
    claims.extend(
        tracing::info_span!("Boolean GKR")
            .in_scope(|| gkr::reduce(&mut ps, program, statement, &layout, execution)),
    );
    #[cfg(not(feature = "flock"))]
    let dense = {
        let bits = tracing::info_span!("Witness binding")
            .in_scope(|| binding::prove(&mut ps, execution, claims, &layout));
        let packed = tracing::info_span!("Witness ring switch")
            .in_scope(|| ring_switch::prove(&mut ps, &layout, execution, &bits));
        tracing::info_span!("Jagged")
            .in_scope(|| jagged::prove(&mut ps, program, statement, &layout, &stack, &packed))
    };
    #[cfg(feature = "flock")]
    let dense = {
        let (mut flock_claims, packed_checks) =
            crate::flock::prove(&mut ps, program, statement, execution)?;
        let bits = tracing::info_span!("Witness binding")
            .in_scope(|| binding::prove_ports(&mut ps, execution, claims, packed_checks, &ports));
        flock_claims.insert(
            0,
            tracing::info_span!("RCS terminal claim")
                .in_scope(|| crate::flock::reduction::rcs_claim(program, statement, &ports, bits)),
        );
        tracing::info_span!("Compact reduction").in_scope(|| {
            crate::flock::reduction::prove(
                &mut ps,
                program,
                statement,
                &layout,
                &stack,
                flock_claims,
            )
        })
    };
    let config = tracing::info_span!("PCS configuration").in_scope(|| {
        execution
            .compiled()
            .pcs_config(layout.stack_log, statement.log_inv_rate as usize)
    });
    tracing::info_span!("PCS opening").in_scope(|| {
        #[cfg(not(feature = "flock"))]
        let open = pcs::stack_open::open_batch_mixed_whir_stacked;
        #[cfg(feature = "flock")]
        let open = pcs::stack_open::open_batch_mixed_whir_stacked_witness;
        open(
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
    Ok(tracing::info_span!("Proof finish").in_scope(|| ps.into_proof()))
}
