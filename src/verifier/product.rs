//! Permutation boundary and radix-four product tree.
use super::Verification;
use std::ops::ControlFlow::Continue;
use super::{
    protocol::{Scalar, Transcript},
    sumcheck::{self, EvaluationClaim},
};
use crate::{E, Statement, transcript::grinding_bits};
/// A bus tuple contains a tag, a key and a zero-padded payload. Absent payload
/// words contribute zero to its independently weighted fingerprint.
fn fingerprint<F: Scalar>(tag: u64, key: u64, payload: &[u64], gamma: &[F], beta: F) -> F {
    [tag, key]
        .into_iter()
        .chain(payload.iter().copied())
        .zip(gamma)
        .fold(beta, |v, (word, &g)| v + g * F::constant(E::new(word, 0)))
}

pub fn boundary_products<F: Scalar>(
    entry_id: usize,
    statement: &Statement,
    final_times: &[u32],
    gamma: &[F],
    beta: F,
) -> [F; 2] {
    let tuple = |tag, key, payload: &[u64]| fingerprint(tag, key, payload, gamma, beta);
    let mut sent = tuple(0, entry_id as u64, &statement.public_input);
    let mut received = F::ONE;
    for (address, initial) in statement.initial_ram.iter().enumerate() {
        sent *= tuple(1, address as u64, initial);
        let timed_address = address as u64 | (u64::from(final_times[address]) << 32);
        let final_value = statement
            .final_ram
            .get(address)
            .map_or(&[][..], Vec::as_slice);
        received *= tuple(1, timed_address, final_value);
    }
    for (address, value) in statement.read_once.iter().enumerate() {
        sent *= tuple(2, address as u64, value);
    }
    [sent, received]
}
/// The donor's radix-four GKR protocol, with two separate roots.
pub(crate) fn verify_tree<T: Transcript>(
    transcript: &mut T,
    variables: usize,
    roots: [T::F; 2],
) -> Verification<[EvaluationClaim<T::F>; 2]> {
    let (mut point, mut values) = (Vec::new(), roots.to_vec());
    let mut remaining = variables;
    while remaining > 0 {
        let step = if remaining % 2 == 1 { 1 } else { 2 };
        let combiner = transcript.sample();
        let EvaluationClaim {
            point: x,
            value: claim,
        } = sumcheck::rounds(
            transcript,
            T::F::poly_eval(&values, combiner),
            (1 << step) + 1,
            point.iter().copied().map(Some),
        )?;
        let children = [
            transcript.next_scalars(1 << step)?,
            transcript.next_scalars(1 << step)?,
        ];
        let products = children
            .each_ref()
            .map(|c| c.iter().copied().fold(T::F::ONE, |v, c| v * c));
        transcript.check_equal(
            claim,
            T::F::poly_eval(&products, combiner),
            "permutation GKR",
        )?;
        transcript.grind_check(grinding_bits(
            (step << usize::from(remaining == step)) as u128,
        ))?;
        let y = transcript.samples(step);
        values = children
            .iter()
            .map(|c| T::F::multilinear_eval(c, &y))
            .collect();
        point = [y, x].concat();
        remaining -= step;
    }
    Continue(std::array::from_fn(|side| EvaluationClaim {
        point: point.clone(),
        value: values[side],
    }))
}
