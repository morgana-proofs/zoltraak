//! LeanVM's instance-sliced witness, evaluated through shared public XOR plans.

use super::linear_plan::{AffinePlan, PlanCache};
use super::operands::OperandLayout;
use super::{BLOCK, BLOCK_WORDS, transpose64};
use crate::Component;
use primitives::field::{F64, F128};
use std::{borrow::Cow, mem::MaybeUninit, sync::Arc};

/// Donor parallel::map_collect allocation, with map_reduce_with_state's reusable worker scratch.
pub(super) fn map_collect_with_state<T: Send, S: Send>(
    n: usize,
    init: impl Fn() -> S + Sync,
    make: impl Fn(&mut S, usize) -> T + Sync,
) -> Vec<T> {
    let mut out: Vec<T> = Vec::with_capacity(n);
    let ptr = parallel::SendPtr(out.as_mut_ptr());
    parallel::map_reduce_with_state(
        n,
        init,
        || (),
        |scratch, (), i| {
            // SAFETY: each task owns one slot; the donor dispatcher completes all writes before returning.
            unsafe {
                ptr.add(i).write(make(scratch, i));
            }
        },
        |(), ()| (),
    );
    // SAFETY: all n slots were initialized once. As in the donor collector, a panic fails the proof.
    unsafe {
        out.set_len(n);
    }
    out
}

/// Immutable compilation, reusable across executions and witness mutations.
pub struct CompiledCircuit {
    input_bits: usize,
    initial: AffinePlan,
    layers: Vec<AffinePlan>,
    layouts: Vec<Arc<OperandLayout>>,
    widths: Vec<usize>,
    offsets: Vec<usize>,
    positions: usize,
    workspace: usize,
    zero_from: Option<usize>,
    keccak: bool,
}

impl CompiledCircuit {
    pub fn new(component: &Component) -> Self {
        // Select the wide donor path only for an exact standard Keccak prefix.
        // Initial padding/formatting and affine exit checks may differ between hash components.
        let keccak = crate::programs::keccak::has_standard_prefix(component);
        let input_bits = component.witness_words as usize * 64;
        let mut cache = PlanCache::new();
        let initial = AffinePlan::new(input_bits, &[&component.initial], &mut cache);
        let mut input = component.initial.len();
        let mut layers = Vec::with_capacity(component.layers.len());
        let mut widths = Vec::with_capacity(component.layers.len());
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
        let layouts = layers
            .iter()
            .take(zero_from.unwrap_or(layers.len()))
            .map(|p| Arc::new(p.operand_layout()))
            .collect::<Vec<_>>();
        let mut positions = input_bits;
        let offsets = layouts
            .iter()
            .map(|layout| {
                let offset = positions;
                positions += layout.pool_width;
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
            positions,
            workspace,
            zero_from,
            keccak,
        }
    }
    pub fn xor_count(&self) -> usize {
        self.layers
            .iter()
            .chain([&self.initial])
            .map(|p| p.xor_count())
            .sum()
    }
    pub(crate) fn is_keccak(&self) -> bool {
        self.keccak
    }
    pub fn instance_pack(&self) -> usize {
        if self.is_keccak() { 512 } else { 16 }
    }
    /// Payload retained by the built-in witness cache; excludes Vec headers and worker scratch.
    pub fn cache_payload_bytes(&self, count: usize) -> usize {
        let pack = self.instance_pack();
        count.div_ceil(pack) * self.positions * (pack / 8)
    }
    pub fn transpose(&self, layer: usize, weights: &[F128], scale: [F128; 3]) -> (Vec<F128>, F128) {
        if layer >= self.layers.len() {
            return (Vec::new(), F128::ZERO);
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
    shared: Option<SharedView>,
    snapshot: bool,
    sparse_mask: bool,
}

struct SharedView {
    rounds: Arc<PackedCircuit>,
    start: usize,
}

pub(crate) fn shared_round_plan() -> Arc<CompiledCircuit> {
    static PLAN: std::sync::OnceLock<Arc<CompiledCircuit>> = std::sync::OnceLock::new();
    PLAN.get_or_init(|| {
        let mut component = crate::programs::keccak::permutation_component();
        component.witness_words = 25;
        component.initial = (0..1600).map(crate::description::AffineBit::wire).collect();
        component.residual = vec![crate::description::AffineBit::constant(false)];
        Arc::new(CompiledCircuit::new(&component))
    })
    .clone()
}

fn state_words(state: &[[u64; 8]], count: usize) -> Vec<[F64; 25]> {
    let mut rows = vec![[F64(0); 25]; count];
    for lane in 0..25 {
        for word in 0..count.div_ceil(64) {
            let mut columns = std::array::from_fn(|b| state[64 * lane + b][word]);
            transpose64(&mut columns);
            for (row, value) in rows[64 * word..].iter_mut().zip(columns) {
                row[lane] = F64(value);
            }
        }
    }
    rows
}

struct InitialBlock {
    component: usize,
    block: usize,
    input: Vec<u64>,
    state: Vec<[F64; 25]>,
}

/// Existing bit-sliced affine entry and transpose kernels for the round cache.
#[allow(clippy::needless_range_loop)] // Preserve the donor's column-transpose indexing.
fn initial_blocks(members: &[(Arc<CompiledCircuit>, Vec<&[F64]>)]) -> Vec<InitialBlock> {
    let tasks = members
        .iter()
        .enumerate()
        .flat_map(|(c, (_, rows))| (0..rows.len().div_ceil(BLOCK)).map(move |g| (c, g)))
        .collect::<Vec<_>>();
    let workspace = members.iter().map(|(p, _)| p.workspace).max().unwrap_or(0);
    map_collect_with_state(
        tasks.len(),
        || vec![[0u64; 8]; workspace],
        |state, t| {
            let (c, g) = tasks[t];
            let (plan, inputs) = &members[c];
            assert!(plan.keccak);
            for slot in 0..plan.input_bits / 64 {
                for w in 0..BLOCK_WORDS {
                    let mut rows = std::array::from_fn(|i| {
                        inputs
                            .get(g * BLOCK + 64 * w + i)
                            .map_or(0, |input| input[slot].0)
                    });
                    transpose64(&mut rows);
                    for b in 0..64 {
                        state[64 * slot + b][w] = rows[b];
                    }
                }
            }
            let input = state[..plan.input_bits].as_flattened().to_vec();
            let count = (inputs.len() - g * BLOCK).min(BLOCK);
            let mask = std::array::from_fn(|w| {
                let n = count.saturating_sub(64 * w).min(64);
                if n == 64 { u64::MAX } else { (1u64 << n) - 1 }
            });
            plan.initial.evaluate(state);
            let initial = (0..1600)
                .map(|j| plan.initial.output(state, j, mask))
                .collect::<Vec<_>>();
            let initial = state_words(&initial, count);
            InitialBlock {
                component: c,
                block: g,
                input,
                state: initial,
            }
        },
    )
}

/// Original committed input planes, plus one shared round cache. Entry maps
/// are evaluated before pooling; only whole sixteen-instance groups are moved.
#[allow(clippy::needless_range_loop)] // Preserve the donor's column-transpose indexing.
pub(crate) fn generate_shared(
    layout: &crate::gkr_layout::SharedKeccak,
    members: &[(Arc<CompiledCircuit>, Vec<&[F64]>)],
) -> (Arc<PackedCircuit>, Vec<Arc<PackedCircuit>>) {
    let blocks = initial_blocks(members);
    let components = layout.components().collect::<Vec<_>>();
    let mut states = vec![[F64(0); 25]; layout.instances()];
    let mut inputs = (0..members.len()).map(|_| Vec::new()).collect::<Vec<_>>();
    let mut masks = vec![[0u64; 8]; layout.instances().div_ceil(BLOCK)];
    for block in blocks {
        let c = block.component;
        let g = block.block;
        let member = layout.member(components[c]).unwrap();
        let start = 16 * member.start + g * BLOCK;
        states[start..start + block.state.len()].copy_from_slice(&block.state);
        for i in start..start + block.state.len() {
            masks[i / BLOCK][i % BLOCK / 64] |= 1u64 << (i % 64);
        }
        inputs[c].push(block.input);
    }
    let rows = states.iter().map(|s| s.as_slice()).collect::<Vec<_>>();
    let source = Arc::new(PackedCircuit::generate_with(
        shared_round_plan(),
        &rows,
        true,
        false,
        Some(&masks),
    ));
    let views = members
        .iter()
        .zip(inputs)
        .zip(&components)
        .map(|(((plan, rows), blocks), &component)| {
            Arc::new(PackedCircuit {
                count: rows.len(),
                input_bits: plan.input_bits,
                widths: plan.widths.clone(),
                plan: plan.clone(),
                blocks,
                shared: Some(SharedView {
                    rounds: source.clone(),
                    start: 16 * layout.member(component).unwrap().start,
                }),
                snapshot: false,
                sparse_mask: false,
            })
        })
        .collect();
    (source, views)
}

/// Only the boundary view is fixed; component provers may store or reconstruct layers freely.
pub enum InputBlock<'a> {
    Pack16(&'a [u16]),
    Block512(&'a [u64]),
}

pub trait PackedInputs: Send + Sync {
    fn input_bits(&self) -> usize;
    fn written(&self) -> usize;
    fn block(&self, g: usize) -> InputBlock<'_>;
}

/// One native u16 per shared wire, representing sixteen component instances.
/// Only real packs are retained; the protocol's remaining instance domain is virtual zero.
pub struct CompactCircuit {
    pub count: usize,
    pub input_bits: usize,
    pub widths: Vec<usize>,
    plan: Arc<CompiledCircuit>,
    packs: Vec<Vec<u16>>,
}

impl CompactCircuit {
    pub fn generate(plan: Arc<CompiledCircuit>, inputs: &[&[F64]]) -> Self {
        Self::generate_many(&[(plan, inputs.to_vec())])
            .pop()
            .unwrap()
    }

    /// All ordinary component packs share one dispatch and fixed worker ping-pong buffers.
    pub(crate) fn generate_many(inputs: &[(Arc<CompiledCircuit>, Vec<&[F64]>)]) -> Vec<Self> {
        let workspace = inputs
            .iter()
            .map(|(plan, _)| plan.workspace)
            .max()
            .unwrap_or(0);
        let jobs = inputs
            .iter()
            .enumerate()
            .flat_map(|(c, (_, rows))| (0..rows.len().div_ceil(16)).map(move |g| (c, g)))
            .collect::<Vec<_>>();
        let packs = map_collect_with_state(
            jobs.len(),
            || (vec![0u16; workspace], vec![0u16; workspace]),
            |(state, next), i| {
                let (c, g) = jobs[i];
                let (plan, rows) = &inputs[c];
                Self::generate_pack(plan, rows, state, next, g)
            },
        );
        let mut grouped = inputs
            .iter()
            .map(|(_, rows)| Vec::with_capacity(rows.len().div_ceil(16)))
            .collect::<Vec<_>>();
        for ((c, _), pack) in jobs.into_iter().zip(packs) {
            grouped[c].push(pack);
        }
        inputs
            .iter()
            .zip(grouped)
            .map(|((plan, inputs), packs)| Self {
                count: inputs.len(),
                input_bits: plan.input_bits,
                widths: plan.widths.clone(),
                plan: plan.clone(),
                packs,
            })
            .collect()
    }

    fn generate_pack(
        plan: &CompiledCircuit,
        inputs: &[&[F64]],
        state: &mut Vec<u16>,
        next: &mut Vec<u16>,
        g: usize,
    ) -> Vec<u16> {
        let mut pack = vec![0u16; plan.positions];
        let active = (inputs.len() - 16 * g).min(16);
        let mask = (u16::MAX as u32 >> (16 - active)) as u16;
        for slot in 0..plan.input_bits / 64 {
            for half in 0..2 {
                let mut bytes = [0u8; 64];
                for (i, word) in bytes.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                    if let Some(input) = inputs.get(16 * g + 8 * half + i) {
                        *word = input[slot].0.to_le_bytes();
                    }
                }
                let mut columns = [0u8; 64];
                // The donor's optimized eight-word bit transpose, without a64-row staging area.
                primitives::bits::bit_transpose_64bytes(&bytes, &mut columns);
                for (bit, &column) in columns.iter().enumerate() {
                    if half == 0 {
                        state[64 * slot + bit] = u16::from(column);
                    } else {
                        state[64 * slot + bit] |= u16::from(column) << 8;
                    }
                }
            }
        }
        pack[..plan.input_bits].copy_from_slice(&state[..plan.input_bits]);
        plan.initial.evaluate(state);
        for (r, out) in next[..plan.initial.outputs()].iter_mut().enumerate() {
            *out = plan.initial.output(state, r, mask);
        }
        std::mem::swap(state, next);
        for (index, affine) in plan.layers.iter().take(plan.layouts.len()).enumerate() {
            affine.evaluate(state);
            let layout = &plan.layouts[index];
            let offset = plan.offsets[index];
            pack[offset] = mask;
            for (out, &node) in pack[offset + 64..][..layout.nodes.len()]
                .iter_mut()
                .zip(&layout.nodes)
            {
                *out = affine.node(state, node);
            }
            let live = affine.outputs() / 3;
            for (r, out) in next[..plan.widths[index]].iter_mut().enumerate() {
                *out = if r < live {
                    let a = affine.output(state, r, mask);
                    let b = affine.output(state, live + r, mask);
                    let c = affine.output(state, 2 * live + r, mask);
                    (a & b) ^ c
                } else {
                    0
                };
            }
            std::mem::swap(state, next);
        }
        pack
    }
    pub fn written(&self) -> usize {
        self.packs.len()
    }
    pub fn input(&self, g: usize) -> &[u16] {
        &self.packs[g][..self.input_bits]
    }
    pub fn layout(&self, index: usize) -> Arc<OperandLayout> {
        self.plan.layouts[index].clone()
    }
    pub fn pool(&self, index: usize, g: usize) -> &[u16] {
        let offset = self.plan.offsets[index];
        &self.packs[g][offset..offset + self.plan.layouts[index].pool_width]
    }
    pub fn operand(&self, index: usize, g: usize, side: usize, j: usize) -> u16 {
        let pool = self.pool(index, g);
        let view = self.plan.layouts[index].views[side][j];
        pool[view.source] ^ if view.constant { pool[0] } else { 0 }
    }
    pub fn max_pool_width(&self) -> usize {
        self.plan
            .layouts
            .iter()
            .map(|l| l.pool_width)
            .max()
            .unwrap_or(0)
    }
    pub fn bytes(&self) -> usize {
        self.packs.iter().map(|p| p.len() * 2).sum()
    }
}
impl PackedInputs for CompactCircuit {
    fn input_bits(&self) -> usize {
        self.input_bits
    }
    fn written(&self) -> usize {
        self.written()
    }
    fn block(&self, g: usize) -> InputBlock<'_> {
        InputBlock::Pack16(self.input(g))
    }
}

impl PackedInputs for PackedCircuit {
    fn input_bits(&self) -> usize {
        self.input_bits
    }
    fn written(&self) -> usize {
        self.blocks.len()
    }
    fn block(&self, g: usize) -> InputBlock<'_> {
        InputBlock::Block512(self.input(g))
    }
}

impl PackedCircuit {
    #[cfg(test)]
    #[allow(clippy::needless_range_loop)] // Preserve the donor's column-transpose indexing.
    pub(super) fn generate(plan: Arc<CompiledCircuit>, inputs: &[&[F64]]) -> Self {
        Self::generate_with(plan, inputs, false, true, None)
    }

    pub(crate) fn generate_keccak(plan: Arc<CompiledCircuit>, inputs: &[&[F64]]) -> Self {
        Self::generate_with(plan, inputs, true, true, None)
    }

    #[allow(clippy::needless_range_loop)]
    fn generate_with(
        plan: Arc<CompiledCircuit>,
        inputs: &[&[F64]],
        keccak: bool,
        store_inputs: bool,
        masks: Option<&[[u64; 8]]>,
    ) -> Self {
        let input_bits = if store_inputs { plan.input_bits } else { 0 };
        let removed = plan.input_bits - input_bits;
        let snapshot = masks.is_some();
        let positions = plan.positions - removed;
        let sources = keccak.then(|| {
            assert!(plan.keccak);
            assert_eq!(plan.initial.outputs(), 1600);
            (0..24)
                .map(|round| {
                    let layout = &plan.layouts[round];
                    assert_eq!(layout.pool_width, 64 + 1600);
                    let mut sources = vec![usize::MAX; 1600];
                    for j in 0..1600 {
                        let (c, a, b) =
                            (layout.views[2][j], layout.views[0][j], layout.views[1][j]);
                        assert!(a.constant && !b.constant);
                        assert_eq!(
                            a.source,
                            layout.views[2][leanvm_verifier::keccak::along(j, 1)].source
                        );
                        assert_eq!(
                            b.source,
                            layout.views[2][leanvm_verifier::keccak::along(j, 2)].source
                        );
                        assert_eq!(c.constant, j < 64 && keccak256::RC[round] >> j & 1 == 1);
                        assert!(c.source >= 64 && c.source < layout.pool_width);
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
                        let block = primitives::filled_vec(
                            (positions + usize::from(snapshot) * 1600) * BLOCK_WORDS,
                            |destination| {
                                let active = (inputs.len() - g * BLOCK).min(BLOCK);
                                let mask = masks.map_or_else(
                                    || {
                                        std::array::from_fn(|w| {
                                            let n = active.saturating_sub(64 * w).min(64);
                                            if n == 64 { u64::MAX } else { (1u64 << n) - 1 }
                                        })
                                    },
                                    |masks| masks[g],
                                );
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
                                    &mut destination[..input_bits * BLOCK_WORDS],
                                    state[..input_bits].as_flattened(),
                                );
                                plan.initial.evaluate(state);
                                for (r, out) in
                                    next[..plan.initial.outputs()].iter_mut().enumerate()
                                {
                                    *out = plan.initial.output(state, r, mask);
                                }
                                std::mem::swap(state, next);
                                for (layer, affine) in
                                    plan.layers.iter().take(plan.layouts.len()).enumerate()
                                {
                                    if snapshot && plan.keccak && layer + 1 == 24 {
                                        stream.copy(
                                            &mut destination[positions * BLOCK_WORDS..],
                                            state[..1600].as_flattened(),
                                        );
                                    }
                                    let keccak_sources =
                                        sources.as_ref().and_then(|s| s.get(layer));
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
                                    let offset = (plan.offsets[layer] - removed) * BLOCK_WORDS;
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
                                            let flat =
                                                |at: usize| state[at..at + 64].as_flattened();
                                            let (ua, ub, uc) = (flat(a), flat(b), flat(c));
                                            for (k, s) in next[a..a + 64]
                                                .as_flattened_mut()
                                                .iter_mut()
                                                .enumerate()
                                            {
                                                *s = ua[k] ^ (!ub[k] & uc[k]);
                                            }
                                        }
                                        for z in
                                            (0..64).filter(|z| keccak256::RC[layer] >> z & 1 == 1)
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
                            },
                        );
                        ptr.add(g).write(MaybeUninit::new(block));
                    },
                    |(), ()| (),
                );
            })
        };
        Self {
            count: inputs.len(),
            input_bits,
            widths: plan.widths.clone(),
            plan,
            blocks,
            shared: None,
            snapshot,
            sparse_mask: masks.is_some_and(|m| m.iter().flatten().any(|&word| word != u64::MAX)),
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
    fn raw_pool(&self, layer: usize, g: usize) -> &[u64] {
        let offset =
            (self.plan.offsets[layer] - (self.plan.input_bits - self.input_bits)) * BLOCK_WORDS;
        &self.blocks[g][offset..offset + self.plan.layouts[layer].pool_width * BLOCK_WORDS]
    }
    pub fn pool(&self, layer: usize, g: usize) -> Cow<'_, [u64]> {
        let Some(shared) = &self.shared else {
            return Cow::Borrowed(self.raw_pool(layer, g));
        };
        let count = (self.count - g * BLOCK).min(BLOCK);
        let start = shared.start + g * BLOCK;
        if start.is_multiple_of(BLOCK) && count == BLOCK {
            return Cow::Borrowed(shared.rounds.raw_pool(layer, start / BLOCK));
        }
        let bits = self.plan.layouts[layer].pool_width;
        let mut out = vec![0u64; bits * 8];
        for (j, row) in out.as_chunks_mut::<8>().0.iter_mut().enumerate() {
            if (1..64).contains(&j) {
                continue;
            }
            let shift = start % 64;
            let first = start / 64;
            let read = |word: usize| {
                if word / 8 < shared.rounds.written() {
                    shared.rounds.raw_pool(layer, word / 8)[8 * j + word % 8]
                } else {
                    0
                }
            };
            for (k, out) in row.iter_mut().enumerate() {
                let n = count.saturating_sub(64 * k).min(64);
                let mask = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
                *out = (read(first + k) >> shift
                    ^ if shift == 0 {
                        0
                    } else {
                        read(first + k + 1) << (64 - shift)
                    })
                    & mask;
            }
        }
        Cow::Owned(out)
    }
    pub(crate) fn transpose(
        &self,
        layer: usize,
        weights: &[F128],
        scale: [F128; 3],
    ) -> (Vec<F128>, F128) {
        self.plan.transpose(layer, weights, scale)
    }
    pub(crate) fn needs_mask(&self) -> bool {
        self.sparse_mask || !self.count.is_multiple_of(256)
    }
    pub(crate) fn bytes(&self) -> usize {
        self.blocks.iter().map(|b| 8 * b.len()).sum()
    }
    pub(crate) fn snapshot_rows(&self) -> Vec<[F64; 25]> {
        assert!(self.snapshot);
        parallel::map_collect(self.written(), |g| {
            let tail = &self.blocks[g][self.blocks[g].len() - 1600 * 8..];
            state_words(tail.as_chunks::<8>().0, (self.count - g * BLOCK).min(BLOCK))
        })
        .into_iter()
        .flatten()
        .collect()
    }
    pub fn operand(&self, layer: usize, g: usize, side: usize, j: usize) -> [u64; 8] {
        self.layout(layer).operand(&self.pool(layer, g), side, j)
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

#[cfg(all(test, not(feature = "flock")))]
mod tests {
    use super::*;
    use crate::description::AffineBit;

    #[test]
    fn shared_keccak_cache_preserves_inputs_and_every_component_round_pool() {
        let first = crate::programs::keccak::permutation_component();
        let mut second = first.clone();
        second.initial[1599] = AffineBit::constant(true);
        second.initial[42] = AffineBit::wire(1651).xor(AffineBit::constant(true));
        let program = crate::Program {
            version: crate::PROTOCOL_VERSION,
            entry: 0,
            components: vec![first, second],
        };
        let plans = program
            .components
            .iter()
            .map(|c| Arc::new(CompiledCircuit::new(c)))
            .collect::<Vec<_>>();
        for counts in [
            [1, 1],
            [15, 17],
            [170, 16],
            [255, 255],
            [511, 2],
            [512, 513],
            [1360, 128],
        ] {
            let shape = crate::gkr_layout::GkrLayout::new(&program, &counts)
                .shared_keccak
                .unwrap();
            let words = counts
                .iter()
                .enumerate()
                .map(|(c, &n)| {
                    (0..n)
                        .map(|i| {
                            (0..50)
                                .map(|j| {
                                    F64((i as u64 * 71 + j + 3 + 13 * c as u64)
                                        .wrapping_mul(0x9e3779b97f4a7c15))
                                })
                                .collect::<Vec<_>>()
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let members = plans
                .iter()
                .zip(&words)
                .map(|(p, rows)| (p.clone(), rows.iter().map(Vec::as_slice).collect()))
                .collect::<Vec<_>>();
            let (source, views) = generate_shared(&shape, &members);
            assert_eq!(source.written(), shape.instances().div_ceil(BLOCK));
            assert_eq!(source.snapshot_rows().len(), shape.instances());
            for (c, (plan, rows)) in members.iter().enumerate() {
                let independent = PackedCircuit::generate_keccak(plan.clone(), rows);
                for g in 0..independent.written() {
                    assert_eq!(views[c].input(g), independent.input(g));
                    for layer in 0..24 {
                        assert_eq!(
                            views[c].pool(layer, g).as_ref(),
                            independent.pool(layer, g).as_ref(),
                            "{counts:?}: component {c}, layer {layer}, block {g}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn only_exact_keccak_rounds_select_wide_storage() {
        let mut component = crate::programs::keccak::permutation_component();
        let plan = CompiledCircuit::new(&component);
        assert!(plan.is_keccak());
        assert_eq!(plan.instance_pack(), 512);
        component.layers[0].left[0].constant ^= true;
        let plan = CompiledCircuit::new(&component);
        assert!(!plan.is_keccak());
        assert_eq!(plan.instance_pack(), 16);
    }

    #[test]
    fn donor_keccak_witness_matches_generic_pools_at_partial_block_boundaries() {
        let mut component = crate::programs::keccak::permutation_component();
        // Hash components also have affine padding in their initial state.
        component.initial[1599] = AffineBit::constant(true);
        let plan = Arc::new(CompiledCircuit::new(&component));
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
