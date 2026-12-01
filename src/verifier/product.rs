//! One permutation argument for calls and Spice RAM, with virtual boundaries.

use crate::claims::EvaluationClaim;
use crate::description::Layout;
use crate::error::require;
use crate::transcript::{
    ONE, ProofTranscript, eq_index, grinding_bits, multilinear_eval, poly_eval, prefix_weight,
};
use crate::{E, Program, Result, Statement};

pub struct Boundary {
    pub final_times: Vec<u32>,
}

pub struct SelectionClaims<F = E> {
    pub point: Vec<F>,
    pub values: [F; 2],
    pub gamma: Vec<F>,
}

/// Each active tuple contributes one affine factor in (beta, gamma).
/// Identity padding has degree zero. Count virtual boundary factors as well.
pub fn fingerprint_degree(program: &Program, statement: &Statement) -> u128 {
    let mut degrees = [
        1 + statement.read_once.len() as u128 + statement.initial_ram.len() as u128,
        statement.initial_ram.len() as u128,
    ];
    for (component, &count) in program.components.iter().zip(&statement.counts) {
        degrees[0] += count as u128 * component.left.len() as u128;
        degrees[1] += count as u128 * component.right.len() as u128;
    }
    degrees[0].max(degrees[1])
}

pub fn read_boundary(transcript: &mut ProofTranscript, statement: &Statement) -> Result<Boundary> {
    let final_times = (0..statement.initial_ram.len())
        .map(|_| {
            let time = transcript.next_scalar()?;
            require(
                time.c1 == 0 && time.c0 <= u32::MAX as u64,
                "RAM final timestamp",
            )?;
            Ok(time.c0 as u32)
        })
        .collect::<Result<_>>()?;
    Ok(Boundary { final_times })
}

pub fn fingerprint(words: &[u64], gamma: &[E], beta: E) -> E {
    words
        .iter()
        .zip(gamma)
        .fold(beta, |v, (&word, &g)| v + g * E::from(crate::K(word)))
}

pub fn boundary_products(
    program: &Program,
    statement: &Statement,
    boundary: &Boundary,
    gamma: &[E],
    beta: E,
) -> [E; 2] {
    let entry: Vec<u64> = [0, program.entry as u64]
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
        let final_tuple: Vec<u64> = [
            1,
            address as u64 | ((boundary.final_times[address] as u64) << 32),
        ]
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

pub fn active_weight(
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    point: &[E],
    side: usize,
) -> E {
    let _span = super::profile::span!("Verify product suppression");
    E::sum(
        program
            .components
            .iter()
            .zip(&statement.counts)
            .enumerate()
            .map(|(c, (component, &count))| {
                let Some(block) = layout.product.blocks[c] else {
                    return crate::transcript::ZERO;
                };
                let (op, yz) = point.split_at(block.port_vars);
                let (y, high) = yz.split_at(block.instance_vars);
                let ports = if side == 0 {
                    &component.left
                } else {
                    &component.right
                };
                eq_index(high, block.offset >> block.variables())
                    * prefix_weight(y, count as usize)
                    * prefix_weight(op, ports.len())
            }),
    )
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

pub fn verify(
    transcript: &mut ProofTranscript,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    boundary: &Boundary,
) -> Result<SelectionClaims> {
    let _span = super::profile::span!("Verify grand product");
    let degree = fingerprint_degree(program, statement);
    transcript.grind_check(grinding_bits(degree))?;
    let gamma = transcript.samples(layout.tuple_words);
    let beta = transcript.sample();
    let roots = [transcript.next_scalar()?, transcript.next_scalar()?];
    let border = boundary_products(program, statement, boundary, &gamma, beta);
    require(
        roots[0] * border[0] == roots[1] * border[1],
        "permutation boundary",
    )?;
    let leaves = verify_tree(transcript, layout.operation_vars(), roots)?;
    let point = leaves[0].point.clone();
    let values = std::array::from_fn(|side| {
        leaves[side].value
            + ONE
            + (beta + ONE) * active_weight(program, statement, layout, &point, side)
    });
    Ok(SelectionClaims {
        point,
        values,
        gamma,
    })
}
