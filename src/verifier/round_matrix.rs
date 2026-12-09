//! Functionals on the fixed theta/rho/pi matrix. Its two 11-bit axes
//! enumerate output and input wires respectively, with zeros beyond wire 1599.
use super::Verification;
use std::ops::ControlFlow::Continue;
use super::{
    keccak::BITS,
    protocol::{Scalar, Transcript},
};
use crate::transcript::{dot, eq_eval, eq_kernel};
use crate::{E};

pub const WIRE_BITS: usize = 11;
pub const MATRIX_BITS: usize = 2 * WIRE_BITS;
pub type WirePoint<F = E> = [F; WIRE_BITS];

/// The eleven output positions affected by one input bit under theta/rho/pi.
pub(crate) const fn image(column: usize) -> [usize; 11] {
    let lane = column / 64;
    let x = lane % 5;
    let z = column % 64;
    let mut out = [0; 11];
    let mut i = 0;
    while i < out.len() {
        let (lane, z) = match i {
            0 => (lane, z),
            1..=5 => (5 * (i - 1) + (x + 1) % 5, z),
            _ => (5 * (i - 6) + (x + 4) % 5, z + 1),
        };
        out[i] = 64 * keccak256::PI[lane] + (z + keccak256::RHO[lane] as usize) % 64;
        i += 1;
    }
    out
}

const IOTA_IMAGES: [[u64; 25]; 24] = {
    let mut all = [[0; 25]; 24];
    let mut round = 0;
    while round < 24 {
        let mut mask = keccak256::RC[round];
        while mask != 0 {
            let positions = image(mask.trailing_zeros() as usize);
            let mut i = 0;
            while i < positions.len() {
                let j = positions[i];
                all[round][j / 64] ^= 1 << (j % 64);
                i += 1;
            }
            mask &= mask - 1;
        }
        round += 1;
    }
    all
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundMatrixClaim<F = E> {
    pub output: WirePoint<F>,
    pub beta: F,
    pub input: WirePoint<F>,
    pub value: F,
}

/// A chi operand combination before the next transpose. The first projection
/// uses ordinary equality on the live wires and has no matrix obligation.
#[derive(Clone)]
pub(super) struct WireWeight<F = E> {
    pub(super) output: WirePoint<F>,
    pub(super) beta: Option<F>,
}

fn lanes<F: Scalar>(point: &WirePoint<F>, beta: Option<F>) -> [F; 25] {
    let eq = F::eq_kernel(&point[6..]);
    std::array::from_fn(|l| match beta {
        None => eq[l],
        Some(b) => {
            let lane = |i| eq[leanvm_verifier::keccak::along(64 * l, i) / 64];
            eq[l] + b * (lane(4) + b * lane(3))
        }
    })
}

fn mask_dot<F: Scalar>(mut mask: u64, bits: &[F]) -> F {
    let mut sum = F::ZERO;
    while mask != 0 {
        sum += bits[mask.trailing_zeros() as usize];
        mask &= mask - 1;
    }
    sum
}

impl<F: Scalar> WireWeight<F> {
    pub(super) fn iota(&self, depth: usize, half: F) -> F {
        let bits = F::eq_kernel(&self.output[..6]);
        let lanes = lanes(&self.output, self.beta);
        let eval = |i: usize| match self.beta {
            None => lanes[0] * mask_dot(keccak256::RC[i], &bits),
            Some(_) => IOTA_IMAGES[i]
                .iter()
                .zip(lanes)
                .filter_map(|(&m, w)| (m != 0).then(|| w * mask_dot(m, &bits)))
                .sum::<F>(),
        };
        let lo = eval(depth);
        lo + half * (lo + eval(depth + 12))
    }
    pub(super) fn live_equality(&self, point: &WirePoint<F>) -> F {
        let a = lanes(&self.output, self.beta);
        F::eq_eval(&self.output[..6], &point[..6]) * F::dot(&a, &F::eq_kernel(&point[6..])[..25])
    }
    fn full(&self) -> Vec<F> {
        let bits = F::eq_kernel(&self.output[..6]);
        lanes(&self.output, self.beta)
            .into_iter()
            .flat_map(|l| bits.iter().map(move |b| *b * l))
            .collect()
    }
}

impl RoundMatrixClaim {
    pub(super) fn weight(&self, point: &[E]) -> E {
        let (out, input) = point.split_at(WIRE_BITS);
        WireWeight {
            output: self.output,
            beta: Some(self.beta),
        }
        .live_equality(out.try_into().expect("round matrix output dimension"))
            * eq_eval(&self.input, input)
    }
    #[cfg(feature = "prover")]
    pub(super) fn output_lanes(&self) -> [E; 25] {
        lanes(&self.output, Some(self.beta))
    }
}

pub(super) fn evaluate(point: &[E]) -> E {
    let (out, input) = point.split_at(WIRE_BITS);
    let transposed = leanvm_verifier::keccak::linear_transpose(&eq_kernel(out)[..BITS]);
    dot(&transposed, &eq_kernel(input)[..BITS])
}

/// Advice is external to the child proof's transcript. Its value and defining
/// points enter the parent's folding transcript before the random combination.
pub(super) struct Projections<'a, T: Transcript> {
    pub advice: Option<&'a [T::F]>,
    pub trace: Option<super::trace::Recording<'a, T>>,
    pub claims: Vec<RoundMatrixClaim<T::F>>,
}
impl<T: Transcript> Default for Projections<'_, T> {
    fn default() -> Self {
        Self {
            advice: None,
            trace: None,
            claims: Vec::new(),
        }
    }
}
impl<T: Transcript> Projections<'_, T> {
    pub(super) fn project(&mut self, w: &WireWeight<T::F>, p: &[T::F]) -> Verification<T::F> {
        let point: &WirePoint<T::F> = p
            .try_into()
            .unwrap_or_else(|_| crate::error::must_not_happen(crate::ErrorPath::Verification, "Keccak wire width"));
        let Some(beta) = w.beta else {
            return Continue(w.live_equality(point));
        };
        let value = if let Some(advice) = self.advice {
            let Some(&value) = advice.get(self.claims.len()) else {
                return std::ops::ControlFlow::Break(());
            };
            value
        } else {
            let dense = T::F::keccak_transpose(&w.full());
            T::F::dot(&dense, &T::F::eq_kernel(point)[..BITS])
        };
        self.claims.push(RoundMatrixClaim {
            output: w.output,
            beta,
            input: *point,
            value,
        });
        Continue(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transcript::{ONE, ZERO};
    #[test]
    fn iota_is_public_for_all_rounds_and_both_halves() {
        let point = std::array::from_fn(|i| E::new(0xa329 + 97 * i as u64, 0x91d + 73 * i as u64));
        let beta = E::new(0x8921, 0x675);
        for b in [None, Some(beta)] {
            let w = WireWeight {
                output: point,
                beta: b,
            };
            let direct = w.full();
            let transposed = match b {
                None => direct,
                Some(_) => leanvm_verifier::keccak::linear_transpose(&direct),
            };
            let rc = |j: usize| mask_dot(keccak256::RC[j], &transposed[..64]);
            for d in 0..12 {
                for h in [ZERO, ONE, E::new(0x9a12, 0x815)] {
                    assert_eq!(w.iota(d, h), rc(d) + h * (rc(d) + rc(d + 12)));
                }
            }
        }
    }
}
