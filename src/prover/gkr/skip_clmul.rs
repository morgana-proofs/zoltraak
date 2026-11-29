// SPDX-License-Identifier: MIT OR Apache-2.0
// Copied from LeanVM experimental keccak_gkr/skip_clmul.rs; generic shared cofactors.
//! The four bit-level rounds' sums over a block, by carry-less products on registers of
//! [`Vector`] lanes (AVX2 and PCLMULQDQ at any width, where GFNI is not): per [`slot`], the
//! polynomial [`skip_row`](crate::prover::gkr::kernels::skip_row) sums over the block.
//!
//! A register holds one value of [`L`] slices, a word each, so the extension is a sum of
//! registers and a slot's products are a register's lanes, at `L` positions' weights at once.
//!
//! Weighted neighbors form linear cofactors on the group's packs, then multiply their pivots' extensions.

use leanvm_verifier::keccak::EMBED_BITS;

use crate::prover::gkr::basis::carry;
use crate::prover::gkr::clmul::{V, Vector};
use crate::prover::gkr::kernels::{GROUP, MIXED, PACKS, embed, slot};

/// Slices to a register, a word each.
const L: usize = 2 * V::N;
/// Words of a cofactor, a weight of two words times an embedding.
const WORDS: usize = 3;
const _: () = assert!(
    2 * (EMBED_BITS - 1) <= 64,
    "a cofactor's top word times an embedding is more than a word"
);

#[inline(always)]
fn load(words: &[u64; L]) -> V {
    // SAFETY: the module is compiled only where `V`'s features are, and `L` words are `2 * N`.
    unsafe { V::load(words.as_ptr()) }
}

/// [`extend_group`](crate::prover::gkr::kernels::extend_group) on registers, for `F` groups at once:
/// `output(i, values)` takes output `i` of every group. The nine vectors of four are made one at a
/// time and passed straight to `output`, so nothing is stored.
#[inline(always)]
fn extend_group<const F: usize>(v: [&[V; GROUP]; F], mut output: impl FnMut(usize, [V; F])) {
    for k in 0..9 {
        // Vector `k` of each group: one of its four, or a sum of them.
        let w: [[V; 4]; F] = std::array::from_fn(|f| {
            std::array::from_fn(|l| {
                let q = |k: usize| v[f][4 * k + l];
                match k {
                    0..4 => q(k),
                    4 => q(0).xor(q(1)),
                    5 => q(2).xor(q(3)),
                    6 => q(0).xor(q(2)),
                    7 => q(1).xor(q(3)),
                    _ => q(0).xor(q(1)).xor(q(2).xor(q(3))),
                }
            })
        });
        if k >= 4 {
            for l in 0..4 {
                output(4 * (k - 4) + l, w.map(|w| w[l]));
            }
        }
        let low = w.map(|w| {
            [
                w[0].xor(w[1]),
                w[2].xor(w[3]),
                w[0].xor(w[2]),
                w[1].xor(w[3]),
            ]
        });
        for l in 0..4 {
            output(20 + 4 * k + l, low.map(|low| low[l]));
        }
        output(56 + k, low.map(|low| low[0].xor(low[1])));
    }
}

/// A cofactor `wa * a + wb * b` on `L` slices' values, a register per word.
#[inline(always)]
fn cofactor(a: V, wa: &[V; 2], b: V, wb: &[V; 2]) -> [V; WORDS] {
    // Per weight word, the even and the odd slices' products.
    let parts: [[V; 2]; 2] = std::array::from_fn(|k| {
        [
            a.clmul::<0x00>(wa[k]).xor(b.clmul::<0x00>(wb[k])),
            a.clmul::<0x11>(wa[k]).xor(b.clmul::<0x11>(wb[k])),
        ]
    });
    let low = |k: usize| parts[k][0].unpacklo(parts[k][1]);
    let high = |k: usize| parts[k][0].high().unpacklo(parts[k][1].high());
    [low(0), high(0).xor(low(1)), high(1)]
}

/// The donor's carry-less cofactor kernel, scheduled by the generic public factor graph.
pub struct SkipBlock<'a> {
    kernel: &'a SkipKernel,
    acc: [[V; WORDS]; 2 * MIXED],
    cache: Vec<[u32; PACKS]>,
    cofactors: [[V; GROUP]; WORDS],
    factors: [V; MIXED],
}
pub struct SkipKernel {
    cache_words: usize,
    batches: Vec<Batch>,
    masks: Vec<Mask>,
}
struct Term {
    sources: [usize; L],
    weights: [V; 2],
}
struct Group {
    pivot: usize,
    terms: Vec<Term>,
}
struct Batch {
    sources: Vec<usize>,
    groups: Vec<Group>,
}
struct Mask {
    source: usize,
    weights: [V; 2],
}

fn position(inputs: &[usize], source: usize) -> usize {
    if source / 8 == 0 {
        source
    } else {
        8 * (1 + inputs.binary_search(&(source / 8)).unwrap()) + source % 8
    }
}
fn weight_vectors(weights: [[u64; 2]; L]) -> [V; 2] {
    std::array::from_fn(|k| load(&weights.map(|w| w[k])))
}
fn gather(cache: &[[u32; PACKS]], sources: &[usize; L], q: usize) -> V {
    load(&std::array::from_fn(|k| u64::from(cache[sources[k]][q])))
}

fn accumulate(
    acc: &mut [[V; WORDS]; 2 * MIXED],
    cofactors: &[[V; GROUP]; WORDS],
    factors: &mut [V; MIXED],
    pivot: &[V; GROUP],
    half: usize,
) {
    extend_group([pivot], |i, [p]| {
        factors[i] = p;
    });
    for (k, cofactor) in cofactors.iter().enumerate() {
        extend_group([cofactor], |i, [c]| {
            let p = factors[i];
            acc[slot(half, i)][k] =
                acc[slot(half, i)][k].xor(p.clmul::<0x00>(c).xor(p.clmul::<0x11>(c)));
        });
    }
}

impl SkipKernel {
    pub fn new(
        weights: &[[u64; 2]],
        layout: &super::operands::OperandLayout,
        needs_mask: bool,
    ) -> Self {
        let batches = layout
            .cofactor_batches
            .iter()
            .map(|batch| {
                let mut groups = Vec::new();
                for &index in &batch.operations {
                    let tile = &layout.cofactors[index];
                    for offset in (0..8).step_by(L) {
                        if !(offset..offset + L)
                            .any(|k| tile.terms.iter().any(|es| es[k].weight != usize::MAX))
                        {
                            continue;
                        }
                        let terms =
                            tile.terms
                                .iter()
                                .map(|es| {
                                    let edges: [_; L] = std::array::from_fn(|k| es[offset + k]);
                                    Term {
                                        sources: edges.map(|e| position(&batch.inputs, e.other)),
                                        weights: weight_vectors(edges.map(|e| {
                                            weights.get(e.weight).copied().unwrap_or([0; 2])
                                        })),
                                    }
                                })
                                .collect();
                        groups.push(Group {
                            pivot: position(&batch.inputs, 8 * tile.pivot + offset),
                            terms,
                        });
                    }
                }
                Batch {
                    sources: batch.inputs.clone(),
                    groups,
                }
            })
            .collect::<Vec<_>>();
        let cache_words = 8 * (1 + batches.iter().map(|b| b.sources.len()).max().unwrap_or(0));
        let masks = if needs_mask {
            super::cofactors::mask_weights(&layout.views, weights, layout.pool_width)
                .as_chunks::<L>()
                .0
                .iter()
                .enumerate()
                .filter(|(_, ws)| ws.iter().any(|&w| w != [0; 2]))
                .map(|(j, &ws)| Mask {
                    source: L * j,
                    weights: weight_vectors(ws),
                })
                .collect()
        } else {
            Vec::new()
        };
        Self {
            cache_words,
            batches,
            masks,
        }
    }
    pub fn scratch(&self) -> Box<SkipBlock<'_>> {
        Box::new(SkipBlock {
            kernel: self,
            acc: [[V::zero(); WORDS]; 2 * MIXED],
            cache: vec![[0; PACKS]; self.cache_words],
            cofactors: [[V::zero(); GROUP]; WORDS],
            factors: [V::zero(); MIXED],
        })
    }
}
impl SkipBlock<'_> {
    pub fn run(&mut self, pool: &[u64], _layout: &super::operands::OperandLayout) {
        self.acc = [[V::zero(); WORDS]; 2 * MIXED];
        for (j, out) in self.cache[..8].iter_mut().enumerate() {
            *out = embed(super::words(pool, j));
        }
        for batch in &self.kernel.batches {
            for (local, &g) in batch.sources.iter().enumerate() {
                for k in 0..8 {
                    self.cache[8 * (1 + local) + k] = embed(super::words(pool, 8 * g + k));
                }
            }
            for group in &batch.groups {
                for half in 0..2 {
                    let sources = std::array::from_fn(|k| group.pivot + k);
                    let pivot =
                        std::array::from_fn(|q| gather(&self.cache, &sources, GROUP * half + q));
                    for q in 0..GROUP {
                        let mut sum = [V::zero(); WORDS];
                        let (pairs, last) = group.terms.as_chunks::<2>();
                        for pair in pairs {
                            let [a, b] = pair
                                .each_ref()
                                .map(|t| gather(&self.cache, &t.sources, GROUP * half + q));
                            for (sum, v) in sum.iter_mut().zip(cofactor(
                                a,
                                &pair[0].weights,
                                b,
                                &pair[1].weights,
                            )) {
                                *sum = sum.xor(v);
                            }
                        }
                        if let Some(t) = last.first() {
                            let a = gather(&self.cache, &t.sources, GROUP * half + q);
                            for (sum, v) in sum.iter_mut().zip(cofactor(
                                a,
                                &t.weights,
                                V::zero(),
                                &[V::zero(); 2],
                            )) {
                                *sum = sum.xor(v);
                            }
                        }
                        for (out, value) in self.cofactors.iter_mut().zip(sum) {
                            out[q] = value;
                        }
                    }
                    accumulate(
                        &mut self.acc,
                        &self.cofactors,
                        &mut self.factors,
                        &pivot,
                        half,
                    );
                }
            }
        }
        let mask = self.cache[0];
        for half in 0..2 {
            let words = &pool[4 * half..][..4];
            if words.iter().all(|&w| w == u64::MAX) || words.iter().all(|&w| w == 0) {
                continue;
            }
            let pivot = std::array::from_fn(|q| V::splat(mask[GROUP * half + q].into()));
            for source in &self.kernel.masks {
                let packed: [[u32; PACKS]; L] =
                    std::array::from_fn(|k| embed(super::words(pool, source.source + k)));
                for q in 0..GROUP {
                    let a = load(&std::array::from_fn(|k| packed[k][GROUP * half + q].into()));
                    for (out, v) in self.cofactors.iter_mut().zip(cofactor(
                        a,
                        &source.weights,
                        V::zero(),
                        &[V::zero(); 2],
                    )) {
                        out[q] = v;
                    }
                }
                accumulate(
                    &mut self.acc,
                    &self.cofactors,
                    &mut self.factors,
                    &pivot,
                    half,
                );
            }
        }
    }
    pub fn get(&self, i: usize) -> [u64; 3] {
        let [sum @ .., _] = carry::<WORDS, { WORDS + 1 }>(&self.acc[i].map(V::sum));
        sum
    }
}
