// SPDX-License-Identifier: MIT OR Apache-2.0
//! LeanVM's sliced round cache. The input planes already contain packed bits.
//! Pack 2p starts at the input, pack 2p+1 at the committed midpoint.
use super::super::{Part, tables::Column};
use crate::{
    programs::keccak::HALF_ROUNDS,
    verifier::keccak::{BITS, INPUT, MIDDLE},
};
use donor::__generic::xor8;
use leanvm_verifier::keccak::along;
use primitives::hash::positions::linear;
const WORDS: usize = 8;
type Plane = [u64; WORDS];
pub(in crate::verifier::prover) struct Cache {
    blocks: Vec<Vec<Plane>>,
}

impl Cache {
    pub(in crate::verifier::prover) fn new(p: &Part) -> Self {
        let blocks = parallel::map_collect(p.n.div_ceil(256), |g| {
            let mut state = vec![[0; WORDS]; BITS];
            // Each incoming 32-bit slice holds two packs of a single state.
            // Interleave its 16-bit packs with the ones from the other state.
            let pair = |a: u64, b: u64| {
                (a & 0xffff)
                    | (b & 0xffff) << 16
                    | (a & 0xffff_0000) << 16
                    | (b & 0xffff_0000) << 32
            };
            let read = |axis, w: usize| match p.input.get(axis) {
                Some(Column::Bits(v)) => {
                    v.get(4 * g + w / 2).copied().unwrap_or(0) >> (32 * (w % 2))
                }
                _ => 0,
            };
            for (j, col) in state.iter_mut().enumerate() {
                *col = std::array::from_fn(|w| pair(read(INPUT + j, w), read(MIDDLE + j, w)));
            }
            let masks: [Plane; 2] = std::array::from_fn(|h| {
                std::array::from_fn(|w| {
                    let n = p.n.saturating_sub(256 * g + 32 * w).min(32);
                    let m = (1u64 << n) - 1;
                    if h == 0 { pair(m, 0) } else { pair(0, m) }
                })
            });
            let size = (1 + HALF_ROUNDS) * BITS;
            let mut cache = Vec::<Plane>::with_capacity(size);
            let (initial, rounds) = cache.spare_capacity_mut()[..size].split_at_mut(BITS);
            // SAFETY: this worker owns its destination until the stream drops and fences its writes.
            let stream = unsafe { primitives::stream::Stream::new() };
            stream.copy(initial, &state);
            let mut u = vec![[0; WORDS]; BITS];
            for (round, dst) in rounds.chunks_exact_mut(BITS).enumerate() {
                linear(&state, &mut u, xor8);
                stream.copy(dst, &u);
                if round + 1 == HALF_ROUNDS {
                    break;
                }
                for lane in 0..25 {
                    let a = 64 * lane;
                    let flat = |at: usize| u[at..at + 64].as_flattened();
                    let (ua, ub, uc) = (flat(a), flat(along(a, 1)), flat(along(a, 2)));
                    for (k, s) in state[a..a + 64].as_flattened_mut().iter_mut().enumerate() {
                        *s = ua[k] ^ (!ub[k] & uc[k]);
                    }
                }
                for (h, mask) in masks.iter().enumerate() {
                    let rc = keccak256::RC[round + h * HALF_ROUNDS];
                    for z in (0..64).filter(|z| (rc >> z) & 1 != 0) {
                        for (w, m) in state[z].iter_mut().zip(mask) {
                            *w ^= m;
                        }
                    }
                }
            }
            drop(stream);
            // SAFETY: each BITS-plane slice, including the initial state, was written above.
            unsafe { cache.set_len(size) };
            cache
        });
        Self { blocks }
    }
    pub(super) fn state(&self, round: usize, g: usize) -> &[u64] {
        self.blocks[g][round * BITS..(round + 1) * BITS].as_flattened()
    }
}
impl Cache {
    pub(in crate::verifier::prover) fn written(&self) -> usize {
        self.blocks.len()
    }
}
