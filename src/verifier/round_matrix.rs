//! Functionals on the fixed theta/rho/pi matrix. Its two 11-bit axes
//! enumerate output and input wires respectively, with zeros beyond wire 1599.
use super::keccak::BITS;
use crate::transcript::{ZERO, dot, eq_eval, eq_kernel};
use crate::{E, Error, Result};

pub const WIRE_BITS: usize = 11;
pub const MATRIX_BITS: usize = 2 * WIRE_BITS;
pub type WirePoint = [E; WIRE_BITS];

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
pub struct RoundMatrixClaim {
    pub output: WirePoint,
    pub beta: E,
    pub input: WirePoint,
    pub value: E,
}

/// A chi operand combination before the next transpose. The first projection
/// uses ordinary equality on the live wires and has no matrix obligation.
#[derive(Clone)]
pub(super) struct WireWeight {
    pub(super) output: WirePoint,
    pub(super) beta: Option<E>,
}

fn lanes(point: &WirePoint, beta: Option<E>) -> [E; 25] {
    let eq = eq_kernel(&point[6..]);
    std::array::from_fn(|l| match beta {
        None => eq[l],
        Some(b) => {
            let lane = |i| eq[leanvm_verifier::keccak::along(64 * l, i) / 64];
            eq[l] + b * (lane(4) + b * lane(3))
        }
    })
}

fn mask_dot(mut mask: u64, bits: &[E]) -> E {
    let mut sum = ZERO;
    while mask != 0 {
        sum += bits[mask.trailing_zeros() as usize];
        mask &= mask - 1;
    }
    sum
}

impl WireWeight {
    pub(super) fn iota(&self, depth: usize, half: E) -> E {
        let bits = eq_kernel(&self.output[..6]);
        let lanes = lanes(&self.output, self.beta);
        let eval = |i: usize| match self.beta {
            None => lanes[0] * mask_dot(keccak256::RC[i], &bits),
            Some(_) => IOTA_IMAGES[i]
                .iter()
                .zip(lanes)
                .filter_map(|(&m, w)| (m != 0).then(|| w * mask_dot(m, &bits)))
                .sum::<E>(),
        };
        let lo = eval(depth);
        lo + half * (lo + eval(depth + 12))
    }
    pub(super) fn live_equality(&self, point: &WirePoint) -> E {
        let a = lanes(&self.output, self.beta);
        eq_eval(&self.output[..6], &point[..6]) * dot(&a, &eq_kernel(&point[6..])[..25])
    }
    fn full(&self) -> Vec<E> {
        let bits = eq_kernel(&self.output[..6]);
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

/// Witness for the recursive round circuit. Each coordinate stores the
/// compressed polynomial actually observed by the child, then its challenge.
#[derive(Default)]
pub(crate) struct ChildTrace {
    pub prefix_end: usize,
    #[cfg(feature = "prover")]
    pub read: leanvm_verifier::Read,
    #[cfg(feature = "prover")]
    pub whir: Vec<super::whir_trace::Level>,
    pub tiling: Vec<TileEvaluation>,
    pub rounds: Vec<ChiTrace>,
    pub endpoint: Option<EndpointTrace>,
}
#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(crate) struct TileEvaluation {
    pub kind: usize,
    pub axes: [Vec<E>; 4],
    pub value: E,
}
#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(crate) struct ChiTrace {
    pub count: usize,
    pub value: E,
    pub mu: [E; 16],
    pub pack: Vec<E>,
    pub old_wire: WirePoint,
    pub old_beta: Option<E>,
    pub coeff: Vec<E>,
    pub xi: E,
    pub nonce: E,
    pub pack_messages: Vec<[E; 3]>,
    pub wire_messages: Vec<[E; 4]>,
    pub operands: [E; 3],
    pub projection: E,
    pub beta: E,
}
#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(crate) struct EndpointTrace {
    pub value: E,
    pub mu: [E; 16],
    pub pack: Vec<E>,
    pub wire: WirePoint,
    pub beta: E,
    pub messages: Vec<[E; 3]>,
    pub opening: E,
}
/// Advice is external to the child proof's transcript. Its value and defining
/// points enter the parent's folding transcript before the random combination.
#[derive(Default)]
pub(super) struct Projections<'a> {
    pub advice: Option<&'a [E]>,
    pub trace: Option<(&'a [E], &'a mut ChildTrace)>,
    pub claims: Vec<RoundMatrixClaim>,
}
impl Projections<'_> {
    pub(super) fn project(&mut self, w: &WireWeight, p: &[E]) -> Result<E> {
        let point: &WirePoint = p
            .try_into()
            .map_err(|_| Error::Statement("Keccak wire width"))?;
        let Some(beta) = w.beta else {
            return Ok(w.live_equality(point));
        };
        let value = if let Some(advice) = self.advice {
            *advice
                .get(self.claims.len())
                .ok_or(Error::Statement("missing Keccak matrix value"))?
        } else {
            let dense = leanvm_verifier::keccak::linear_transpose(&w.full());
            dot(&dense, &eq_kernel(point)[..BITS])
        };
        self.claims.push(RoundMatrixClaim {
            output: w.output,
            beta,
            input: *point,
            value,
        });
        Ok(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transcript::ONE;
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
