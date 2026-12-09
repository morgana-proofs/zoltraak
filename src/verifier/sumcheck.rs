//! Low-coordinate-first sumcheck. The caller checks the terminal identity.
use super::Verification;
use std::ops::ControlFlow::Continue;
use super::protocol::{Scalar, Transcript};
use crate::{E};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct EvaluationClaim<F = E> {
    pub point: Vec<F>,
    pub value: F,
}

pub(super) fn verify<T: Transcript>(
    transcript: &mut T,
    value: T::F,
    variables: usize,
    degree: usize,
) -> Verification<EvaluationClaim<T::F>> {
    rounds(
        transcript,
        value,
        degree + 1,
        std::iter::repeat_n(None, variables),
    )
}

pub(super) fn rounds<T: Transcript>(
    transcript: &mut T,
    mut value: T::F,
    count: usize,
    equalities: impl ExactSizeIterator<Item = Option<T::F>>,
) -> Verification<EvaluationClaim<T::F>> {
    let mut point = Vec::with_capacity(equalities.len());
    for equality in equalities {
        let coefficients = transcript.sumcheck_round_poly(count, value, equality)?;
        let challenge = transcript.sample();
        point.push(challenge);
        value = T::F::poly_eval(&coefficients, challenge);
    }
    Continue(EvaluationClaim { point, value })
}
