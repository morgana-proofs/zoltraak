//! Factored equality weights and the donor's composed Keccak linear transpose.

use crate::boolean::{active_weight, input_width, pullback};
use crate::description::Layout;
use crate::transcript::{ONE, ZERO, dot, eq_kernel};
use crate::{E, Program};
use leanvm_verifier::keccak::{along, linear_transpose};

/// The donor's bit/lane split: a wire query stays as two small equality tables.
pub(crate) struct WireWeights {
    bits: Vec<E>,
    lanes: Vec<E>,
}

impl WireWeights {
    pub(crate) fn new(point: &[E]) -> Self {
        let (bits, lanes) = point.split_at(point.len().min(6));
        Self {
            bits: eq_kernel(bits),
            lanes: eq_kernel(lanes),
        }
    }

    pub(crate) fn dot(&self, weights: &[E]) -> E {
        assert!(weights.len() <= self.bits.len() * self.lanes.len());
        E::sum(
            weights
                .chunks(self.bits.len())
                .zip(&self.lanes)
                .map(|(row, &lane)| lane * dot(&self.bits[..row.len()], row)),
        )
    }

    pub(crate) fn prefix(&self, length: usize) -> Vec<E> {
        assert!(length <= self.bits.len() * self.lanes.len());
        self.lanes
            .iter()
            .flat_map(|&lane| self.bits.iter().map(move |&bit| lane * bit))
            .take(length)
            .collect()
    }

    pub(crate) fn keccak_transpose(&self, component: E, beta: E, round: usize) -> (Vec<E>, E) {
        // The donor's lane/bit factorization, for our A=L[j+1]+1, B=L[j+2],
        // C=L[j]+iota batching order. The heavy theta/rho/pi transpose is imported.
        let lane_weights: [E; 25] = std::array::from_fn(|lane| {
            let shifted = |k| self.lanes[along(64 * lane, k) / 64];
            component * (shifted(4) + beta * (shifted(3) + beta * self.lanes[lane]))
        });
        let weights: Vec<E> = (0..1600)
            .map(|j| lane_weights[j / 64] * self.bits[j % 64])
            .collect();
        let iota = E::sum(
            (0..64)
                .filter(|&bit| keccak256::RC[round] >> bit & 1 != 0)
                .map(|bit| self.bits[bit]),
        );
        let constant = component * E::sum(self.lanes[..25].iter().copied())
            + component * beta * beta * self.lanes[0] * iota;
        (linear_transpose(&weights), constant)
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn transpose(
    program: &Program,
    counts: &[u32],
    layout: &Layout,
    layer: usize,
    wire: &WireWeights,
    components: &[E],
    beta: E,
    mu: &[E; 16],
    point: &[E],
    shared: Option<&crate::gkr_layout::SharedKeccak>,
) -> (Vec<Vec<E>>, E) {
    let _span = super::profile::span!("Verify layer transpose");
    let sparse = {
        let _span = super::profile::span!("Verify sparse matrix equality prefix");
        let width = program
            .components
            .iter()
            .enumerate()
            .filter(|&(c, component)| {
                counts[c] != 0
                    && layer < component.layers.len()
                    && !(layout.keccak.get(c) == Some(&true) && layer < 24)
            })
            .map(|(_, component)| component.layers[layer].left.len())
            .max()
            .unwrap_or(0);
        wire.prefix(width)
    };
    let mut constant = ZERO;
    let rows = program
        .components
        .iter()
        .enumerate()
        .map(|(c, component)| {
            if counts[c] == 0
                || layer >= component.layers.len()
                || shared.is_some_and(|p| p.contains(c) && c != p.first())
            {
                return Vec::new();
            }
            let _span = super::profile::span!("Verify layer component", component_id = c);
            let matrix_span =
                super::profile::span!("Verify declared layer matrix", component_id = c);
            let (out, affine) = if layout.keccak.get(c) == Some(&true) && layer < 24 {
                let _span = super::profile::span!("Verify factored Keccak matrix");
                wire.keccak_transpose(components[c], beta, layer)
            } else {
                let _span = super::profile::span!("Verify sparse component matrix");
                let mut out = vec![ZERO; input_width(component, layer)];
                let map = &component.layers[layer];
                let affine = E::sum([
                    pullback(&map.left, &sparse, components[c], &mut out),
                    pullback(&map.right, &sparse, components[c] * beta, &mut out),
                    pullback(&map.add, &sparse, components[c] * beta * beta, &mut out),
                ]);
                (out, affine)
            };
            drop(matrix_span);
            let _span = super::profile::span!("Verify layer suppression");
            let factor = if let Some(shared) = shared.filter(|p| p.first() == c) {
                shared.active_weight(mu, point, ONE)
            } else {
                active_weight(mu, point, counts[c] as usize, ONE)
            };
            constant += affine * factor;
            out
        })
        .collect();
    (rows, constant)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(not(feature = "flock"))]
    use crate::description::{AffineBit, ProductLayout, WordSource};

    fn field(i: usize) -> E {
        E::new((19 * i + 7) as u64, (31 * i + 11) as u64)
    }

    #[test]
    fn factored_queries_match_full_tables_and_partial_dense_dots() {
        for variables in [0, 1, 5, 6, 7, 11, 13] {
            for special in [false, true] {
                let point = (0..variables)
                    .map(|i| {
                        if special && i % 3 != 0 {
                            if i % 3 == 1 { ZERO } else { ONE }
                        } else {
                            field(i)
                        }
                    })
                    .collect::<Vec<_>>();
                let full = eq_kernel(&point);
                let factored = WireWeights::new(&point);
                for length in [0, 1, 3, 63, 64, 65, 1600, 2882, full.len()] {
                    if length > full.len() {
                        continue;
                    }
                    let coefficients = (0..length).map(field).collect::<Vec<_>>();
                    assert_eq!(factored.prefix(length), full[..length]);
                    assert_eq!(
                        factored.dot(&coefficients),
                        dot(&full[..length], &coefficients)
                    );
                }
            }
        }
    }

    #[cfg(not(feature = "flock"))]
    #[test]
    fn donor_factored_keccak_adjoint_matches_every_expanded_round_and_affine_constant() {
        let program = Program {
            version: crate::PROTOCOL_VERSION,
            entry: 0,
            components: vec![crate::programs::keccak::permutation_component()],
        };
        for variables in [11, 13] {
            let layout = Layout {
                x: variables,
                y: 11,
                z: 0,
                product: ProductLayout::default(),
                depth: 24,
                tuple_words: 2,
                stack_log: 16,
                words: 50,
                offsets: vec![0],
                keccak: vec![true],
                gkr: Default::default(),
            };
            for mode in 0..3 {
                let point = (0..variables)
                    .map(|i| match mode {
                        1 if i % 4 == 0 => ZERO,
                        2 if i % 4 == 0 => ONE,
                        _ => field(i),
                    })
                    .collect::<Vec<_>>();
                let wire = WireWeights::new(&point);
                let full = eq_kernel(&point);
                let beta = [ZERO, ONE, field(91)][mode];
                let components = [field(93)];
                let mu = std::array::from_fn(field);
                let instance = (0..7).map(|i| field(101 + i)).collect::<Vec<_>>();
                for round in 0..24 {
                    let counts = [if round % 3 == 0 { 3 } else { 1360 }];
                    let expected = crate::boolean::transpose(
                        &program,
                        &counts,
                        round,
                        &full,
                        &components,
                        beta,
                        &mu,
                        &instance,
                        ONE,
                    );
                    let got = transpose(
                        &program,
                        &counts,
                        &layout,
                        round,
                        &wire,
                        &components,
                        beta,
                        &mu,
                        &instance,
                        None,
                    );
                    assert_eq!(
                        got, expected,
                        "variables={variables}, mode={mode}, round={round}"
                    );
                }
            }
        }
    }

    #[cfg(not(feature = "flock"))]
    #[test]
    fn prepared_kernel_recognition_rejects_a_changed_keccak_map() {
        let mut component = crate::programs::keccak::permutation_component();
        component.right = vec![vec![WordSource::Constant(0); 2]];
        let mut program = Program {
            version: crate::PROTOCOL_VERSION,
            entry: 0,
            components: vec![component],
        };
        let statement = crate::Statement {
            counts: vec![1],
            public_input: vec![],
            initial_ram: vec![],
            final_ram: vec![],
            read_once: vec![],
            log_inv_rate: 1,
        };
        assert!(
            crate::Verifier::new(&program, crate::Digest([0; 32]))
                .unwrap()
                .layout(&statement)
                .unwrap()
                .keccak[0]
        );
        program.components[0].layers[7].left[17] = AffineBit::wire(0);
        assert!(
            !crate::Verifier::new(&program, crate::Digest([0; 32]))
                .unwrap()
                .layout(&statement)
                .unwrap()
                .keccak[0]
        );
    }
}
