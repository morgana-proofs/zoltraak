//! Permutation boundary and radix-four product tree.
use super::sumcheck::EvaluationClaim;
use crate::{
    E, Result, Statement,
    error::require,
    transcript::{ONE, ProofTranscript, grinding_bits, multilinear_eval, poly_eval},
};
fn fingerprint(words: &[u64], gamma: &[E], beta: E) -> E {
    words
        .iter()
        .zip(gamma)
        .fold(beta, |v, (&word, &g)| v + g * E::new(word, 0))
}

pub fn boundary_products(
    entry_id: usize,
    statement: &Statement,
    final_times: &[u32],
    gamma: &[E],
    beta: E,
) -> [E; 2] {
    let entry: Vec<u64> = [0, entry_id as u64]
        .into_iter()
        .chain(statement.public_input.iter().copied())
        .collect();
    let mut products = [fingerprint(&entry, gamma, beta), ONE];
    for (address, initial) in statement.initial_ram.iter().enumerate() {
        let initial: Vec<u64> = [1, address as u64]
            .into_iter()
            .chain(initial.iter().copied())
            .collect();
        let final_values: Vec<u64> = if statement.final_ram.is_empty() {
            vec![0; statement.initial_ram[address].len()]
        } else {
            statement.final_ram[address].clone()
        };
        let final_tuple: Vec<u64> = [1, address as u64 | ((final_times[address] as u64) << 32)]
            .into_iter()
            .chain(final_values)
            .collect();
        products[0] *= fingerprint(&initial, gamma, beta);
        products[1] *= fingerprint(&final_tuple, gamma, beta);
    }
    for (address, value) in statement.read_once.iter().enumerate() {
        let tuple: Vec<u64> = [2, address as u64]
            .into_iter()
            .chain(value.iter().copied())
            .collect();
        products[0] *= fingerprint(&tuple, gamma, beta);
    }
    products
}
/// The donor's radix-four GKR protocol, with two separate roots.
pub fn verify_tree(
    transcript: &mut ProofTranscript,
    variables: usize,
    roots: [E; 2],
) -> Result<[EvaluationClaim; 2]> {
    let (mut point, mut values) = (Vec::new(), roots.to_vec());
    let mut remaining = variables;
    while remaining > 0 {
        let step = if remaining % 2 == 1 { 1 } else { 2 };
        let combiner = transcript.sample();
        let equalities = point.iter().copied().map(Some).collect::<Vec<_>>();
        let (x, claim) = leanvm_verifier::transcript::sumcheck(
            transcript,
            poly_eval(&values, combiner),
            (1 << step) + 1,
            &equalities,
        )?;
        let children = [
            transcript.next_scalars(1 << step)?,
            transcript.next_scalars(1 << step)?,
        ];
        let products = children
            .each_ref()
            .map(|c| c.iter().copied().fold(ONE, |v, c| v * c));
        require(claim == poly_eval(&products, combiner), "permutation GKR")?;
        transcript.grind_check(grinding_bits(
            (step << usize::from(remaining == step)) as u128,
        ))?;
        let y = transcript.samples(step);
        values = children
            .iter()
            .map(|c| multilinear_eval(c, &y))
            .collect::<std::result::Result<_, _>>()?;
        point = [y, x].concat();
        remaining -= step;
    }
    Ok(std::array::from_fn(|side| EvaluationClaim {
        point: point.clone(),
        value: values[side],
    }))
}
