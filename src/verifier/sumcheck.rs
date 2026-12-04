/// An MLE evaluation on the indicated oracle. Incoming claims are already bound.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluationClaim {
    pub point: Vec<E>,
    pub value: E,
}

use crate::transcript::{ProofTranscript, poly_eval};
use crate::{E, Result};

/// Low-coordinate-first sumcheck. The terminal identity belongs to the caller.
pub fn verify(
    transcript: &mut ProofTranscript,
    mut value: E,
    variables: usize,
    degree: usize,
) -> Result<EvaluationClaim> {
    let mut point = Vec::with_capacity(variables);
    for _ in 0..variables {
        let coefficients = transcript.sumcheck_round_poly(degree + 1, value, None)?;
        let r = transcript.sample();
        point.push(r);
        value = poly_eval(&coefficients, r);
    }
    Ok(EvaluationClaim { point, value })
}
