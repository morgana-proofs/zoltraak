//! Reading a value also binds it; reductions never observe incoming claims again.

pub use leanvm_verifier::multilinear::{dot, eq_eval, eq_kernel, multilinear_eval, poly_eval};
pub use leanvm_verifier::transcript::{Transcript as ProofTranscript, grinding_bits};

pub const ZERO: crate::E = crate::E::new(0, 0);
pub const ONE: crate::E = crate::E::new(1, 0);

pub(crate) fn eq_index(point: &[crate::E], index: usize) -> crate::E {
    point.iter().enumerate().fold(ONE, |v, (b, &r)| {
        v * if index >> b & 1 == 1 { r } else { ONE + r }
    })
}

/// Sum of the equality weights at indices below n, without a hypercube table.
pub(crate) fn prefix_weight(point: &[crate::E], n: usize) -> crate::E {
    if n >= 1usize << point.len() {
        return ONE;
    }
    let (mut same, mut total) = (ONE, ZERO);
    for (b, &r) in point.iter().enumerate().rev() {
        if n >> b & 1 == 1 {
            total += same * (ONE + r);
            same *= r;
        } else {
            same *= ONE + r;
        }
    }
    total
}
