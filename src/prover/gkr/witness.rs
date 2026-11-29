//! LeanVM's instance-sliced witness, evaluated through shared public XOR plans.

use super::linear_plan::{AffinePlan, PlanCache};
use super::operands::OperandLayout;
use super::{BLOCK, BLOCK_WORDS, transpose64};
use crate::Component;
use crate::description::AffineBit;
use primitives::field::{F64, F128};
use std::{mem::MaybeUninit, sync::Arc};

/// Immutable compilation, reusable across executions and witness mutations.
pub struct CompiledCircuit {
    input_bits: usize,
    initial: AffinePlan,
    layers: Vec<AffinePlan>,
    layouts: Vec<Arc<OperandLayout>>,
    widths: Vec<usize>,
    offsets: Vec<usize>,
    words: usize,
    workspace: usize,
    zero_from: Option<usize>,
    final_width: usize,
}

impl CompiledCircuit {
    pub fn new(component: &Component, depth: usize) -> Self {
        let input_bits = component.witness_words as usize * 64;
        let mut cache = PlanCache::new();
        let initial = AffinePlan::new(input_bits, &[&component.initial], &mut cache);
        let mut input = component.initial.len();
        let mut layers = Vec::with_capacity(depth);
        let mut widths = Vec::with_capacity(depth);
        for layer in &component.layers {
            layers.push(AffinePlan::new(
                input,
                &[&layer.left, &layer.right, &layer.add],
                &mut cache,
            ));
            input = layer.left.len();
            widths.push(input.next_multiple_of(64));
        }
        let final_width = input;
        let zero_output = component.residual.len() == final_width
            && component
                .residual
                .iter()
                .enumerate()
                .all(|(j, row)| !row.constant && row.terms == [j as u32]);
        let linear_last = component
            .layers
            .last()
            .unwrap()
            .left
            .iter()
            .chain(&component.layers.last().unwrap().right)
            .all(|row| !row.constant && row.terms.is_empty());
        let zero_from = zero_output.then_some(component.layers.len() - usize::from(linear_last));
        let identity = (0..input)
            .map(|r| AffineBit::wire(r as u32))
            .collect::<Vec<_>>();
        let zero = vec![AffineBit::default(); input];
        for _ in layers.len()..if zero_from.is_some() {
            layers.len()
        } else {
            depth
        } {
            layers.push(AffinePlan::new(
                input,
                &[&zero, &zero, &identity],
                &mut cache,
            ));
            widths.push(input.next_multiple_of(64));
        }
        let layouts = layers
            .iter()
            .take(zero_from.unwrap_or(layers.len()))
            .map(|p| Arc::new(p.operand_layout()))
            .collect::<Vec<_>>();
        let mut words = input_bits * BLOCK_WORDS;
        let offsets = layouts
            .iter()
            .map(|layout| {
                let offset = words;
                words += layout.pool_width * BLOCK_WORDS;
                offset
            })
            .collect();
        let workspace = layers
            .iter()
            .chain([&initial])
            .map(|p| p.workspace())
            .chain(widths.iter().copied())
            .chain([input_bits, initial.outputs().next_multiple_of(64)])
            .max()
            .unwrap();
        Self {
            input_bits,
            initial,
            layers,
            layouts,
            widths,
            offsets,
            words,
            workspace,
            zero_from,
            final_width,
        }
    }
    pub fn statistics(&self) -> serde_json::Value {
        serde_json::json!({
            "linear_xors":self.xor_count(),
            "pool_positions":self.layouts.iter().map(|l| l.pool_width).sum::<usize>(),
            "cofactor_positions":self.layouts.iter().flat_map(|l| &l.cofactors).map(|t| (0..8).filter(|&k| t.terms.iter().any(|es| es[k].weight != usize::MAX)).count()).sum::<usize>() + self.layouts.iter().flat_map(|l| &l.cycles).map(|c| c.sources.len().div_ceil(2) * c.live).sum::<usize>(),
            "cycle_lengths":self.layouts.iter().flat_map(|l| &l.cycles).map(|c| c.sources.len()).collect::<std::collections::BTreeSet<_>>(),
            "cycle_groups":self.layouts.iter().map(|l| l.cycles.len()).sum::<usize>(),
            "cycle_edges":self.layouts.iter().flat_map(|l| &l.cycles).map(|c| c.weights.len() * c.live).sum::<usize>(),
            "cofactor_terms":self.layouts.iter().flat_map(|l| &l.cofactors).map(|t| t.terms.len()).sum::<usize>(),
            "irregular_cofactor_terms":self.layouts.iter().flat_map(|l| &l.cofactors).flat_map(|t| &t.terms).filter(|es| !es[0].other.is_multiple_of(8) || !(0..8).all(|k| es[k].other == es[0].other + k)).count(),
            "product_batches":self.layouts.iter().map(|l| l.product_batches.len()).sum::<usize>(),
            "cofactor_batches":self.layouts.iter().map(|l| l.cofactor_batches.len()).sum::<usize>(),
            "max_product_inputs":self.layouts.iter().flat_map(|l| &l.product_batches).map(|b| b.inputs.len()).max().unwrap_or(0),
            "max_cofactor_inputs":self.layouts.iter().flat_map(|l| &l.cofactor_batches).map(|b| b.inputs.len()).max().unwrap_or(0),
            "max_cofactor_outputs":self.layouts.iter().flat_map(|l| &l.cofactor_batches).map(|b| b.operations.len()).max().unwrap_or(0)
        })
    }
    pub fn xor_count(&self) -> usize {
        self.layers
            .iter()
            .chain([&self.initial])
            .map(|p| p.xor_count())
            .sum()
    }
    pub fn transpose(&self, layer: usize, weights: &[F128], scale: [F128; 3]) -> (Vec<F128>, F128) {
        if layer >= self.layers.len() {
            return (
                weights[..self.final_width]
                    .iter()
                    .map(|&w| w * scale[2])
                    .collect(),
                F128::ZERO,
            );
        }
        self.layers[layer].pullback(weights, scale)
    }
    pub(crate) fn is_zero_layer(&self, layer: usize) -> bool {
        self.zero_from.is_some_and(|from| layer >= from)
    }
    pub(crate) fn has_stored_layers(&self) -> bool {
        !self.layouts.is_empty()
    }
}

pub struct PackedCircuit {
    pub count: usize,
    pub input_bits: usize,
    pub widths: Vec<usize>,
    plan: Arc<CompiledCircuit>,
    blocks: Vec<Vec<u64>>,
}

/// Only the boundary view is fixed; component provers may store or reconstruct layers freely.
pub trait PackedInputs: Send + Sync {
    fn input_bits(&self) -> usize;
    fn written(&self) -> usize;
    fn input(&self, g: usize) -> &[u64];
}

impl PackedInputs for PackedCircuit {
    fn input_bits(&self) -> usize {
        self.input_bits
    }
    fn written(&self) -> usize {
        self.blocks.len()
    }
    fn input(&self, g: usize) -> &[u64] {
        self.input(g)
    }
}

impl PackedCircuit {
    #[allow(clippy::needless_range_loop)] // Preserve the donor's column-transpose indexing.
    pub fn generate(plan: Arc<CompiledCircuit>, inputs: &[&[F64]]) -> Self {
        Self::generate_with(plan, inputs, false)
    }

    pub(crate) fn generate_keccak(plan: Arc<CompiledCircuit>, inputs: &[&[F64]]) -> Self {
        Self::generate_with(plan, inputs, true)
    }

    #[allow(clippy::needless_range_loop)]
    fn generate_with(plan: Arc<CompiledCircuit>, inputs: &[&[F64]], keccak: bool) -> Self {
        let sources = keccak.then(|| {
            assert_eq!(plan.initial.outputs(), 1600);
            assert!(plan.layers.len() >= 24);
            (0..24)
                .map(|r| {
                    let layout = &plan.layouts[r];
                    assert_eq!(layout.pool_width, 1664);
                    let mut sources = vec![usize::MAX; 1600];
                    for j in 0..1600 {
                        let c = layout.views[2][j];
                        let a = layout.views[0][j];
                        let b = layout.views[1][j];
                        assert!(a.constant && !b.constant);
                        assert_eq!(
                            a.source,
                            layout.views[2][leanvm_verifier::keccak::along(j, 1)].source
                        );
                        assert_eq!(
                            b.source,
                            layout.views[2][leanvm_verifier::keccak::along(j, 2)].source
                        );
                        assert_eq!(c.constant, j < 64 && keccak256::RC[r] >> j & 1 == 1);
                        assert!(c.source >= 64 && c.source < 1664);
                        sources[c.source - 64] = j;
                    }
                    assert!(sources.iter().all(|&j| j != usize::MAX));
                    sources
                })
                .collect::<Vec<_>>()
        });
        let n = inputs.len().div_ceil(BLOCK);
        // SAFETY: each block task initializes exactly its own output slot. A block initializes
        // the committed input and every padded shared-value pool before publishing it.
        let blocks = unsafe {
            primitives::filled_vec(n, |out: &mut [MaybeUninit<Vec<u64>>]| {
                let ptr = parallel::SendPtr(out.as_mut_ptr());
                parallel::map_reduce_with_state(
                    n,
                    || {
                        (
                            vec![[0u64; 8]; plan.workspace],
                            vec![[0u64; 8]; plan.workspace],
                        )
                    },
                    || (),
                    |(state, next), _, g| {
                        let block = primitives::filled_vec(plan.words, |destination| {
                            let active = (inputs.len() - g * BLOCK).min(BLOCK);
                            let mask = std::array::from_fn(|w| {
                                let n = active.saturating_sub(64 * w).min(64);
                                if n == 64 { u64::MAX } else { (1u64 << n) - 1 }
                            });
                            for slot in 0..plan.input_bits / 64 {
                                for w in 0..BLOCK_WORDS {
                                    let mut rows = std::array::from_fn(|i| {
                                        inputs
                                            .get(g * BLOCK + 64 * w + i)
                                            .map_or(0, |input| input[slot].0)
                                    });
                                    transpose64(&mut rows);
                                    for z in 0..64 {
                                        state[64 * slot + z][w] = rows[z];
                                    }
                                }
                            }
                            // The cache is consumed only after this task returns. Fence once for
                            // the entire region, as in the donor's round-cache producer.
                            let stream = primitives::stream::Stream::new();
                            stream.copy(
                                &mut destination[..plan.input_bits * BLOCK_WORDS],
                                state[..plan.input_bits].as_flattened(),
                            );
                            plan.initial.evaluate(state);
                            for (r, out) in next[..plan.initial.outputs()].iter_mut().enumerate() {
                                *out = plan.initial.output(state, r, mask);
                            }
                            std::mem::swap(state, next);
                            for (layer, affine) in
                                plan.layers.iter().take(plan.layouts.len()).enumerate()
                            {
                                let keccak_sources = sources.as_ref().and_then(|s| s.get(layer));
                                if keccak_sources.is_some() {
                                    // LeanVM witness.rs::block, including its whole-lane chi pass.
                                    primitives::hash::positions::linear(
                                        &state[..1600],
                                        &mut next[..1600],
                                        super::xor8,
                                    );
                                    std::mem::swap(state, next);
                                } else {
                                    affine.evaluate(state);
                                }
                                let width = plan.widths[layer];
                                let live = affine.outputs() / 3;
                                let offset = plan.offsets[layer];
                                let layout = &plan.layouts[layer];
                                let mut head = [[0u64; 8]; 64];
                                head[0] = mask;
                                stream.copy(
                                    &mut destination[offset..offset + 64 * BLOCK_WORDS],
                                    head.as_flattened(),
                                );
                                for start in (0..layout.nodes.len()).step_by(64) {
                                    let mut tile = [[0u64; 8]; 64];
                                    for (k, (out, &node)) in
                                        tile.iter_mut().zip(&layout.nodes[start..]).enumerate()
                                    {
                                        *out = match keccak_sources {
                                            Some(sources) => state[sources[start + k]],
                                            None => affine.node(state, node),
                                        };
                                    }
                                    let offset = offset + (64 + start) * BLOCK_WORDS;
                                    stream.copy(
                                        &mut destination[offset..offset + 64 * BLOCK_WORDS],
                                        tile.as_flattened(),
                                    );
                                }
                                if keccak_sources.is_some() {
                                    for lane in 0..25 {
                                        let a = 64 * lane;
                                        let b = leanvm_verifier::keccak::along(a, 1);
                                        let c = leanvm_verifier::keccak::along(a, 2);
                                        let flat = |at: usize| state[at..at + 64].as_flattened();
                                        let (ua, ub, uc) = (flat(a), flat(b), flat(c));
                                        for (k, s) in next[a..a + 64]
                                            .as_flattened_mut()
                                            .iter_mut()
                                            .enumerate()
                                        {
                                            *s = ua[k] ^ (!ub[k] & uc[k]);
                                        }
                                    }
                                    for z in (0..64).filter(|z| keccak256::RC[layer] >> z & 1 == 1)
                                    {
                                        for (word, &mask) in next[z].iter_mut().zip(&mask) {
                                            *word ^= mask;
                                        }
                                    }
                                } else {
                                    for (r, out) in next[..width].iter_mut().enumerate() {
                                        *out = if r < live {
                                            let a = affine.output(state, r, mask);
                                            let b = affine.output(state, live + r, mask);
                                            let c = affine.output(state, 2 * live + r, mask);
                                            std::array::from_fn(|k| (a[k] & b[k]) ^ c[k])
                                        } else {
                                            [0; 8]
                                        };
                                    }
                                }
                                std::mem::swap(state, next);
                            }
                        });
                        ptr.add(g).write(MaybeUninit::new(block));
                    },
                    |(), ()| (),
                );
            })
        };
        Self {
            count: inputs.len(),
            input_bits: plan.input_bits,
            widths: plan.widths.clone(),
            plan,
            blocks,
        }
    }

    pub fn written(&self) -> usize {
        self.blocks.len()
    }
    pub fn input(&self, g: usize) -> &[u64] {
        &self.blocks[g][..self.input_bits * BLOCK_WORDS]
    }
    pub fn layout(&self, layer: usize) -> Arc<OperandLayout> {
        self.plan.layouts[layer].clone()
    }
    pub fn pool(&self, layer: usize, g: usize) -> &[u64] {
        let offset = self.plan.offsets[layer];
        &self.blocks[g][offset..offset + self.plan.layouts[layer].pool_width * BLOCK_WORDS]
    }
    pub fn operand(&self, layer: usize, g: usize, side: usize, j: usize) -> [u64; 8] {
        self.plan.layouts[layer].operand(self.pool(layer, g), side, j)
    }
    pub fn max_pool_width(&self) -> usize {
        self.plan
            .layouts
            .iter()
            .map(|l| l.pool_width)
            .max()
            .unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn donor_keccak_witness_matches_generic_pools_at_partial_block_boundaries() {
        let mut component = crate::programs::keccak::permutation_component();
        // Hash components also have affine padding in their initial state.
        component.initial[1599] = AffineBit::constant(true);
        let plan = Arc::new(CompiledCircuit::new(&component, 25));
        for count in [0, 1, 511, 512, 513] {
            let words = (0..count)
                .map(|i| {
                    (0..50)
                        .map(|j| F64((i as u64 * 71 + j + 3).wrapping_mul(0x9e3779b97f4a7c15)))
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let inputs = words.iter().map(Vec::as_slice).collect::<Vec<_>>();
            let generic = PackedCircuit::generate(plan.clone(), &inputs);
            let specialized = PackedCircuit::generate_keccak(plan.clone(), &inputs);
            assert_eq!(generic.blocks, specialized.blocks, "count {count}");
        }
    }
}
