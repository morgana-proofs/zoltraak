//! Transpose arbitrary affine Boolean tuple maps into a witness functional.

use super::product::SelectionClaims;
use crate::Program;
use crate::description::{Layout, WordSource};
use crate::witness_claim::{InstanceWeight, LinearField, WitnessClaim, eq_index};

/// Transpose one output chunk. Return its known constant contribution.
pub fn pullback<F: LinearField>(
    source: &WordSource,
    gamma: F,
    row: &mut [F],
    embed: impl Fn(u64) -> F,
) -> F {
    pullback_to(source, gamma, row, embed, |j| j)
}

fn pullback_to<F: LinearField>(
    source: &WordSource,
    gamma: F,
    row: &mut [F],
    embed: impl Fn(u64) -> F,
    index: impl Fn(usize) -> usize,
) -> F {
    match source {
        WordSource::Constant(value) => gamma * embed(*value),
        WordSource::Witness(word) => {
            for (b, out) in row[index(64 * *word as usize)..][..64]
                .iter_mut()
                .enumerate()
            {
                *out += gamma * embed(1 << b);
            }
            F::default()
        }
        WordSource::Affine(rows) => {
            let mut constant = F::default();
            for (b, bit) in rows.iter().enumerate() {
                let coefficient = gamma * embed(1 << b);
                for &j in &bit.terms {
                    row[index(j as usize)] += coefficient;
                }
                if bit.constant {
                    constant += coefficient;
                }
            }
            constant
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub fn selection_form<F: LinearField>(
    program: &Program,
    counts: &[u32],
    layout: &Layout,
    claims: &SelectionClaims<F>,
    lambda: F,
    one: F,
    embed: impl Fn(u64) -> F + Copy,
) -> WitnessClaim<F> {
    selection_form_inner(
        program,
        counts,
        layout,
        claims,
        lambda,
        one,
        |c| program.components[c].witness_words as usize,
        |_, source, gamma, row| pullback(source, gamma, row, embed),
    )
}

#[cfg(all(feature = "flock", feature = "prover"))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn selection_form_ports(
    program: &Program,
    counts: &[u32],
    layout: &Layout,
    ports: &crate::flock::reduction::PortLayout,
    claims: &SelectionClaims<primitives::field::F128>,
    lambda: primitives::field::F128,
    one: primitives::field::F128,
    embed: impl Fn(u64) -> primitives::field::F128 + Copy,
) -> WitnessClaim<primitives::field::F128> {
    use primitives::field::{F128, mul4};
    let basis: [F128; 64] = std::array::from_fn(|b| embed(1u64 << b));
    selection_form_inner(
        program,
        counts,
        layout,
        claims,
        lambda,
        one,
        |c| ports.words[c].len(),
        |c, source, gamma, row| {
            let scaled = || {
                let mut weights = [F128::ZERO; 64];
                for (out, basis) in weights
                    .as_chunks_mut::<4>()
                    .0
                    .iter_mut()
                    .zip(basis.as_chunks::<4>().0)
                {
                    *out = mul4(*basis, [gamma; 4]);
                }
                weights
            };
            match source {
                WordSource::Constant(value) => gamma * embed(*value),
                WordSource::Witness(word) => {
                    let weights = scaled();
                    let start = 64 * ports.inverse[c][*word as usize];
                    for (out, &w) in row[start..start + 64].iter_mut().zip(&weights) {
                        *out += w;
                    }
                    F128::ZERO
                }
                WordSource::Affine(bits) => {
                    if bits.iter().all(|b| b.terms.is_empty()) {
                        let constant = bits
                            .iter()
                            .enumerate()
                            .fold(0u64, |v, (b, row)| v | u64::from(row.constant) << b);
                        return gamma * embed(constant);
                    }
                    let weights = scaled();
                    let mut constant = F128::ZERO;
                    for (b, bit) in bits.iter().enumerate() {
                        for &input in &bit.terms {
                            row[64 * ports.inverse[c][input as usize / 64]
                                + input as usize % 64] += weights[b];
                        }
                        if bit.constant {
                            constant += weights[b];
                        }
                    }
                    constant
                }
            }
        },
    )
}

#[allow(clippy::too_many_arguments)]
fn selection_form_inner<F: LinearField>(
    program: &Program,
    counts: &[u32],
    layout: &Layout,
    claims: &SelectionClaims<F>,
    lambda: F,
    one: F,
    width: impl Fn(usize) -> usize,
    pullback: impl Fn(usize, &WordSource, F, &mut [F]) -> F,
) -> WitnessClaim<F> {
    let _span = super::profile::span!("Verify tuple transpose");
    let mut value = claims.values[0] + lambda * claims.values[1];
    let mut weights = Vec::new();
    let mut instances = Vec::new();
    for (c, component) in program.components.iter().enumerate() {
        let mut row = vec![F::default(); 64 * width(c)];
        let Some(block) = layout.product.blocks[c] else {
            weights.push(row);
            instances.push(InstanceWeight::equality(&[], one));
            continue;
        };
        let (op, yz) = claims.point.split_at(block.port_vars);
        let (y, high) = yz.split_at(block.instance_vars);
        let cw = eq_index(high, block.offset >> block.variables(), one);
        let mut constant = F::default();
        let matrix_span = super::profile::span!("Verify tuple matrix");
        for (ports, scale) in [(&component.left, one), (&component.right, lambda)] {
            for (i, tuple) in ports.iter().enumerate() {
                let weight = scale * eq_index(op, i, one) * cw;
                for (source, &gamma) in tuple.iter().zip(&claims.gamma) {
                    constant += pullback(c, source, weight * gamma, &mut row);
                }
            }
        }
        drop(matrix_span);
        let factor_span = super::profile::span!("Verify tuple instance factors");
        let instance = InstanceWeight::equality(y, one);
        // Constants only occur at live instances, not at identity-padded leaves.
        let prefix = crate::boolean::active_weight(
            &std::array::from_fn(|i| instance.head.get(i).copied().unwrap_or_default()),
            &instance.tail,
            counts[c] as usize,
            one,
        );
        value += constant * prefix;
        drop(factor_span);
        weights.push(row);
        instances.push(instance);
    }
    WitnessClaim {
        value,
        weights,
        instances,
    }
}

#[cfg(all(test, feature = "flock", feature = "prover"))]
#[test]
fn compact_selection_is_exactly_the_retained_original_coefficients() {
    use primitives::field::{F64, F128};
    let (program, statement, execution, _) =
        crate::programs::keccak_merkle::solve(&[[7u8; 32], [19u8; 32], [43u8; 32], [71u8; 32]]);
    let layout = execution.compiled().layout(&statement).unwrap();
    let ports = crate::flock::reduction::PortLayout::new(&program, &layout);
    let field = |i: usize| {
        F128::new(
            (i as u64 + 3).wrapping_mul(0x9e3779b97f4a7c15),
            (i as u64 + 7).wrapping_mul(0x123456789abcdef),
        )
    };
    let claims = SelectionClaims {
        point: (0..layout.operation_vars()).map(field).collect(),
        values: [field(901), field(902)],
        gamma: (0..layout.tuple_words).map(|i| field(1000 + i)).collect(),
    };
    let original = selection_form(
        &program,
        &statement.counts,
        &layout,
        &claims,
        field(903),
        F128::ONE,
        |w| F128::from(F64(w)),
    );
    let compact = selection_form_ports(
        &program,
        &statement.counts,
        &layout,
        &ports,
        &claims,
        field(903),
        F128::ONE,
        |w| F128::from(F64(w)),
    );
    assert_eq!(original.value, compact.value);
    for c in 0..program.components.len() {
        for (word, &rank) in ports.inverse[c].iter().enumerate() {
            if rank == usize::MAX {
                assert!(
                    original.weights[c][64 * word..64 * (word + 1)]
                        .iter()
                        .all(|v| *v == F128::ZERO)
                );
            }
        }
        for (rank, &word) in ports.words[c].iter().enumerate() {
            assert_eq!(
                &compact.weights[c][64 * rank..64 * (rank + 1)],
                &original.weights[c][64 * word..64 * (word + 1)]
            );
        }
        for i in 0..statement.counts[c] as usize {
            assert_eq!(
                original.instances[c].at(i, F128::ONE),
                compact.instances[c].at(i, F128::ONE)
            );
        }
    }
}
