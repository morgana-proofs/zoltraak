//! Reading a value also binds it; reductions never observe incoming claims again.

pub use leanvm_verifier::multilinear::{dot, eq_eval, eq_kernel, multilinear_eval, poly_eval};
pub use leanvm_verifier::transcript::{Transcript as ProofTranscript, grinding_bits};

pub const ZERO: crate::E = crate::E::new(0, 0);
pub const ONE: crate::E = crate::E::new(1, 0);

pub(crate) fn eq_index<F: crate::verifier::protocol::Scalar>(point: &[F], index: usize) -> F {
    point.iter().enumerate().fold(F::ONE, |v, (b, &r)| {
        v * if index >> b & 1 == 1 { r } else { F::ONE + r }
    })
}

/// Sum of the equality weights at indices below n, without a hypercube table.
pub(crate) fn prefix_weight<F: crate::verifier::protocol::Scalar>(point: &[F], n: usize) -> F {
    if n >= 1usize << point.len() {
        return F::ONE;
    }
    let (mut same, mut total) = (F::ONE, F::ZERO);
    for (b, &r) in point.iter().enumerate().rev() {
        if n >> b & 1 == 1 {
            total += same * (F::ONE + r);
            same *= r;
        } else {
            same *= F::ONE + r;
        }
    }
    total
}
