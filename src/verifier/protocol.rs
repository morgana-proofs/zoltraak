//! The algebra and transcript operations of an execution proof. Protocol code
//! branches on public dimensions. An equality involving a proof value goes
//! through `check_equal` so it is also a check in the extracted verifier.

use super::Verification;
use std::ops::ControlFlow::Continue;
use crate::E;
use std::fmt::Debug;
use std::iter::Sum;
use std::ops::{Add, AddAssign, Mul, MulAssign};

pub(crate) trait Scalar:
    Copy + Debug + Default + Add<Output = Self> + AddAssign + Mul<Output = Self> + MulAssign + Sum
{
    const ZERO: Self;
    const ONE: Self;
    fn constant(value: E) -> Self;
    fn eq_kernel(point: &[Self]) -> Vec<Self>;
    fn eq_eval(left: &[Self], right: &[Self]) -> Self;
    fn dot(left: &[Self], right: &[Self]) -> Self;
    fn poly_eval(coefficients: &[Self], point: Self) -> Self;
    fn multilinear_eval(table: &[Self], point: &[Self]) -> Self;
    fn keccak_transpose(weights: &[Self]) -> Vec<Self>;
}

impl Scalar for E {
    const ZERO: Self = E::ZERO;
    const ONE: Self = E::ONE;
    fn constant(value: E) -> E {
        value
    }
    fn eq_kernel(point: &[E]) -> Vec<E> {
        crate::transcript::eq_kernel(point)
    }
    fn eq_eval(left: &[E], right: &[E]) -> E {
        crate::transcript::eq_eval(left, right)
    }
    fn dot(left: &[E], right: &[E]) -> E {
        crate::transcript::dot(left, right)
    }
    fn poly_eval(coefficients: &[E], point: E) -> E {
        crate::transcript::poly_eval(coefficients, point)
    }
    fn multilinear_eval(table: &[E], point: &[E]) -> E {
        crate::transcript::multilinear_eval(table, point).unwrap_or_else(|error| {
            crate::error::must_not_happen(crate::ErrorPath::Verification, error)
        })
    }
    fn keccak_transpose(weights: &[E]) -> Vec<E> {
        leanvm_verifier::keccak::linear_transpose(weights)
    }
}

pub(crate) trait Transcript {
    type F: Scalar;
    fn next_scalar(&mut self) -> Verification<Self::F>;
    fn sample(&mut self) -> Self::F;
    fn grind_check(&mut self, bits: u32) -> Verification<()>;
    fn check_equal(&mut self, left: Self::F, right: Self::F, label: &'static str) -> Verification<()>;
    fn samples(&mut self, n: usize) -> Vec<Self::F> {
        (0..n).map(|_| self.sample()).collect()
    }
    fn next_scalars(&mut self, n: usize) -> Verification<Vec<Self::F>> {
        let mut values = Vec::with_capacity(n);
        for _ in 0..n {
            values.push(self.next_scalar()?);
        }
        Continue(values)
    }
    /// The linear coefficient is determined by the old sum in plain mode.
    /// In equality-weighted mode the constant coefficient is determined.
    fn sumcheck_round_poly(
        &mut self,
        count: usize,
        claim: Self::F,
        equality: Option<Self::F>,
    ) -> Verification<Vec<Self::F>>;
}

/// Level zero is registered before the IOP. The same commitment authenticates
/// the ring-switched tiled opening and the out-of-domain claim at the end.
pub(super) trait CommitmentTranscript: Transcript {
    type Lanes: Copy;
    type Root;
    type Ood;
    fn commit_stack(&mut self, stack: usize, rate: usize, lanes: Self::Lanes)
    -> Verification<Self::Root>;
    fn read_ood(&mut self, stack: usize) -> Verification<Self::Ood>;
    fn open_stack(&mut self, opening: StackOpening<Self>) -> Verification<()>
    where
        Self: Sized;
}

pub(super) struct StackOpening<T: CommitmentTranscript> {
    pub root: T::Root,
    pub ood: T::Ood,
    pub stack: usize,
    pub rate: usize,
    pub lanes: T::Lanes,
    pub witness: WordSlices<T::F>,
}

/// The 64 bit-slice evaluations at a common point on the compact word table.
pub(super) struct WordSlices<F> {
    pub point: Vec<F>,
    pub values: Vec<F>,
}
