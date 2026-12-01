use crate::E;

/// An MLE evaluation on the indicated oracle. Incoming claims are already bound.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluationClaim {
    pub point: Vec<E>,
    pub value: E,
}

/// The sixty-four bit slices at one point of the word/instance/component domain.
#[derive(Clone, Debug)]
pub struct SliceClaim {
    pub point: Vec<E>,
    pub values: [E; 64],
}
