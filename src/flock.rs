//! Local-check stage for the experimental Flock proof domain.

use crate::witness_claim::WitnessClaim;
use crate::{Program, Result, Statement};

fn pending(program: &Program, statement: &Statement) {
    for (component, &count) in statement.counts.iter().enumerate() {
        if count != 0
            && program.components[component]
                .residual
                .iter()
                .any(|row| row.constant || !row.terms.is_empty())
        {
            todo!("implement Flock checks for component {component}");
        }
    }
}

#[cfg(feature = "prover")]
pub(crate) fn prove(
    _transcript: &mut crate::prover::ProverState,
    program: &Program,
    statement: &Statement,
    _layout: &crate::description::Layout,
    _execution: &crate::prover::Execution,
) -> Result<Vec<WitnessClaim<primitives::field::F128>>> {
    pending(program, statement);
    Ok(Vec::new())
}

pub(crate) fn verify<'a>(
    _transcript: &mut crate::transcript::ProofTranscript,
    program: &Program,
    statement: &Statement,
    _layout: &crate::description::Layout,
) -> Result<Vec<crate::verifier::multiclaim::OpeningClaim<'a>>> {
    pending(program, statement);
    Ok(Vec::new())
}
