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
    match source {
        WordSource::Constant(value) => gamma * embed(*value),
        WordSource::Witness(word) => {
            for (b, out) in row[64 * *word as usize..][..64].iter_mut().enumerate() {
                *out += gamma * embed(1 << b);
            }
            F::default()
        }
        WordSource::Affine(rows) => {
            let mut constant = F::default();
            for (b, bit) in rows.iter().enumerate() {
                let coefficient = gamma * embed(1 << b);
                for &j in &bit.terms {
                    row[j as usize] += coefficient;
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
    let _span = super::profile::span!("Verify tuple transpose");
    let mut value = claims.values[0] + lambda * claims.values[1];
    let mut weights = Vec::new();
    let mut instances = Vec::new();
    for (c, component) in program.components.iter().enumerate() {
        let mut row = vec![F::default(); 64 * component.witness_words as usize];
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
                    constant += pullback(source, weight * gamma, &mut row, embed);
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
