//! Owned or shared immutable K-valued commitment input.
use primitives::field::F64;
use std::{ops::Deref, sync::Arc};

#[derive(Debug)]
pub enum WitnessStack {
    Owned(Vec<F64>),
    Shared(Arc<Vec<F64>>),
}
impl Default for WitnessStack {
    fn default() -> Self {
        Self::Owned(Vec::new())
    }
}
impl From<Vec<F64>> for WitnessStack {
    fn from(v: Vec<F64>) -> Self {
        Self::Owned(v)
    }
}
impl From<Arc<Vec<F64>>> for WitnessStack {
    fn from(v: Arc<Vec<F64>>) -> Self {
        Self::Shared(v)
    }
}
impl Deref for WitnessStack {
    type Target = [F64];
    fn deref(&self) -> &[F64] {
        match self {
            Self::Owned(v) => v,
            Self::Shared(v) => v.as_slice(),
        }
    }
}
