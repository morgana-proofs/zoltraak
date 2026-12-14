//! Share equal bit columns between XMSS sponges and their Keccak calls.
//! The plan depends only on public row counts. Witness comparisons validate
//! that plan, never select which lanes to share.
use super::circuit::{self as components, REGISTRY};
use crate::{
    Error, Result, literal_id,
    verifier::{
        Header, Interval, Program, Tile, View,
        prover::{
            KECCAK_INPUT, KECCAK_OUTPUT, KeccakInputBlocks, pack_shared_frames, shared_capacity,
            sparse_blocks,
        },
        shape::offset,
    },
};

/// Physical representation of the same XMSS execution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum XmssLayout {
    /// The existing dense packer (sparse Keccak inputs on aggregate leaves).
    Original,
    /// Reuse matching sponge columns and choose the smallest fitting domain.
    Shared,
    /// Reuse the same columns but retain the original domain width.
    Wide,
}

impl XmssLayout {
    /// Standalone policy for one-layer XMSS. Share when the largest
    /// permutation block can use short-sponge columns. That one block
    /// contains at least half the calls. The packer still checks the
    /// actual frame counts and values, including for invalid signatures.
    pub fn for_batch(signatures: usize) -> Self {
        let Ok(n) = u32::try_from(signatures) else {
            return Self::Original;
        };
        let calls = 100 * u64::from(n);
        let short = 92 * u64::from(n);
        if calls > 0 && short >= 1 << calls.ilog2() {
            Self::Shared
        } else {
            Self::Original
        }
    }
}

const SHORT: usize = literal_id!(REGISTRY; components::sponge_short);
const FULL: usize = literal_id!(REGISTRY; components::sponge_full);
pub(in crate::programs) const PERM: usize = literal_id!(REGISTRY; components::keccak_f);

// Short frame: 9 arguments then 25 returned lanes. Full frame: 20
// arguments, 25 absorbed-state lanes, then 25 returned lanes.
const SHORT_OUTPUT: usize = 9;
const FULL_OUTPUT: usize = 45;
const SHORT_INPUTS: [(usize, usize); 7] = [(0, 0), (1, 1), (4, 3), (5, 4), (7, 6), (8, 7), (9, 8)];

/// A grouped signature job ends with its full-sponge calls. Join signatures
/// as [all short, all full] so each source order matches its sponge's rows.
pub(in crate::programs) fn collect_full(
    frames: &mut [Vec<Vec<u64>>],
    full: &mut Vec<Vec<u64>>,
) -> Result<()> {
    let short = frames[SHORT].len();
    if frames[PERM].len() != short + frames[FULL].len() {
        return Err(Error::Statement("XMSS sponge call counts"));
    }
    full.extend(frames[PERM].drain(short..));
    Ok(())
}

fn matches(keccak: &[u64], sponge: &[u64], component: usize) -> bool {
    let start = if component == SHORT {
        SHORT_OUTPUT
    } else {
        FULL_OUTPUT
    };
    if keccak.len() != 50 || sponge.len() != start + 25 || keccak[..25] != sponge[start..] {
        return false;
    }
    let input = &keccak[25..];
    if component == SHORT {
        SHORT_INPUTS.iter().all(|&(a, b)| input[a] == sponge[b])
            && input[3] == 0
            && input[11..16] == [0; 5]
            && input[17..25] == [0; 8]
    } else {
        input[17..25] == sponge[37..45]
    }
}

/// A set bit b denotes a canonical block of 2^b rows. Move complete calls
/// (including the input used for the midpoint) into matching Keccak blocks.
fn align(
    frames: &mut [Vec<Vec<u64>>],
    masks: [(usize, usize); 2],
    mut sparse: usize,
) -> Result<()> {
    let count = frames[PERM].len();
    let short = frames[SHORT].len();
    if count != short + frames[FULL].len() {
        return Err(Error::Statement("XMSS permutation count"));
    }
    let mut ordered = vec![Vec::new(); count];
    let (sponges, rest) = frames.split_at_mut(PERM);
    let calls = &mut rest[0];
    for (component, mut mask) in masks {
        let sponge = &sponges[component];
        while mask != 0 {
            let b = mask.trailing_zeros() as usize;
            let n = 1 << b;
            mask -= n;
            let y = offset(count as u64, b) as usize;
            let z = offset(sponge.len() as u64, b) as usize;
            let src = z + if component == SHORT { 0 } else { short };
            let block = &mut calls[src..src + n];
            if !block
                .iter()
                .zip(&sponge[z..z + n])
                .all(|(k, s)| matches(k, s, component))
            {
                return Err(Error::Statement("XMSS shared Keccak columns"));
            }
            ordered[y..y + n].swap_with_slice(block);
        }
    }
    let mut unused = std::mem::take(calls).into_iter().filter(|r| !r.is_empty());
    // Remaining calls are still ordered short before full. Place as many
    // short calls as possible in whole blocks, retaining zero-lane sparsity
    // even where the sponge and permutation have different block sizes.
    while sparse != 0 {
        let b = sparse.trailing_zeros() as usize;
        let n = 1 << b;
        sparse -= n;
        let start = offset(count as u64, b) as usize;
        for slot in &mut ordered[start..start + n] {
            let row = unused
                .next()
                .ok_or(Error::Statement("missing sparse XMSS call"))?;
            if row.len() != 50 || row[36..41] != [0; 5] || row[42..50] != [0; 8] {
                return Err(Error::Statement("XMSS zero Keccak lanes"));
            }
            *slot = row;
        }
    }
    for slot in ordered.iter_mut().filter(|r| r.is_empty()) {
        *slot = unused
            .next()
            .ok_or(Error::Statement("missing XMSS permutation"))?;
    }
    *calls = ordered;
    Ok(())
}

// A leaf's parent verifies every descriptor. Sharing a small block can
// add as many tiles as sharing 65,536 calls. Prefer the largest blocks,
// spending only slack within the final committed lane on smaller copies.
#[derive(Clone, Copy, Debug)]
struct Blocks {
    short: usize,
    full: usize,
    sparse: usize,
}

impl Blocks {
    fn new(n: usize, short: usize, full: usize) -> Self {
        let s = n & short;
        let f = n & full & !s;
        Self {
            short: s,
            full: f,
            sparse: sparse_blocks(n & !(s | f), short - s),
        }
    }

    fn saved(self) -> usize {
        46 * self.short + 33 * self.full + 13 * self.sparse
    }

    fn for_leaf(mut self, n: usize, short: usize, dense: usize) -> Self {
        let capacity = shared_capacity(dense - self.saved());
        let mut matched = self.short | self.full;
        // Keep at least one shared block for an explicit sharing request.
        while matched.count_ones() > 1 {
            matched &= matched - 1;
            let mut next = Self {
                short: self.short & matched,
                full: self.full & matched,
                sparse: 0,
            };
            next.sparse = sparse_blocks(n & !matched, short - next.short);
            if dense - next.saved() > capacity {
                break;
            }
            self = next;
        }
        self
    }
}

pub(in crate::programs) fn pack(
    program: &Program,
    frames: &mut [Vec<Vec<u64>>],
    layout: XmssLayout,
    recursive: bool,
) -> Result<(Header, Vec<u64>)> {
    if frames.len() != program.components.len() || frames.len() <= PERM {
        return Err(Error::Statement("XMSS frame count"));
    }
    let n = frames[PERM].len();
    let short = frames[SHORT].len();
    let full = frames[FULL].len();
    if n != short + full || n > u32::MAX as usize {
        return Err(Error::Statement("XMSS permutation count"));
    }
    // Count the round-12 state in addition to each endpoint frame.
    let dense = frames
        .iter()
        .map(|rows| rows.len() * rows.first().map_or(0, Vec::len))
        .sum::<usize>()
        + 25 * n;
    let mut blocks = Blocks::new(n, short, full);
    if recursive {
        // Validate lengths before subtracting the projected savings.
        if frames[PERM].iter().any(|row| row.len() != 50) {
            return Err(Error::Statement("XMSS permutation frame width"));
        }
        blocks = blocks.for_leaf(n, short, dense);
    }
    let Blocks {
        short: s,
        full: f,
        sparse,
    } = blocks;
    let masks = [(SHORT, s), (FULL, f)];
    align(frames, masks, sparse)?;
    let retained = [
        KeccakInputBlocks {
            instances: s,
            lanes: &[(2, 3), (6, 7), (10, 11), (16, 17)],
        },
        KeccakInputBlocks {
            instances: f,
            lanes: &[(0, 17)],
        },
        KeccakInputBlocks {
            instances: sparse,
            lanes: &[(0, 11), (16, 17)],
        },
    ];
    let (mut header, words) = pack_shared_frames(program, frames, &retained, s | f, recursive)?;
    if layout == XmssLayout::Wide {
        // The original direct aggregate packer already omits 13 zero inputs
        // in every selected short block. Padding stays within that domain.
        let omitted = if recursive {
            13 * sparse_blocks(n, short)
        } else {
            0
        };
        header.word_bits = header
            .word_bits
            .max((dense - omitted).next_power_of_two().ilog2() as u8);
    }
    for (component, mut mask) in masks {
        if program.components[component].view != View::Bit
            || program.components[component].boolean_words.is_some()
        {
            return Err(Error::Statement("XMSS sponge view"));
        }
        while mask != 0 {
            let b = mask.trailing_zeros() as u8;
            mask -= 1 << b;
            // One tile covers 64 bit planes across this entire instance block.
            let mut alias = |target: usize, source: usize| -> Result<()> {
                let bit = (source * 64) as u64;
                let donor = header
                    .tiles
                    .iter()
                    .find(|t| {
                        t.component as usize == component
                            && t.instance_bits == b
                            && bit >= t.local.offset
                            && bit - t.local.offset < 1 << t.local.free_bits
                    })
                    .ok_or(Error::Statement("missing XMSS sponge tile"))?;
                let source_offset = donor.source_offset + ((bit - donor.local.offset) << b);
                header.tiles.push(Tile {
                    component: PERM as u32,
                    local: Interval {
                        offset: target as u64,
                        free_bits: 6,
                    },
                    instance_bits: b,
                    source_offset,
                });
                Ok(())
            };
            let output = if component == SHORT {
                SHORT_OUTPUT
            } else {
                FULL_OUTPUT
            };
            for lane in 0..25 {
                alias(KECCAK_OUTPUT + 64 * lane, output + lane)?;
            }
            if component == SHORT {
                for (lane, source) in SHORT_INPUTS {
                    alias(KECCAK_INPUT + 64 * lane, source)?;
                }
            } else {
                for lane in 17..25 {
                    alias(KECCAK_INPUT + 64 * lane, 20 + lane)?;
                }
            }
        }
    }
    Ok((header, words))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_mismatched_endpoints_and_nonzero_omissions() {
        // A short block with an otherwise valid all-zero frame. Each
        // mutation changes exactly one plane that would be shared or omitted.
        for lane in [0, 24, 25, 25 + 9, 25 + 3, 25 + 11, 25 + 24] {
            let mut frames = vec![vec![]; PERM + 1];
            frames[SHORT].push(vec![0; SHORT_OUTPUT + 25]);
            frames[PERM].push(vec![0; 50]);
            frames[PERM][0][lane] = 1;
            assert!(align(&mut frames, [(SHORT, 1), (FULL, 0)], 0).is_err());
        }
        let mut frames = vec![vec![]; PERM + 1];
        frames[FULL].push(vec![0; FULL_OUTPUT + 25]);
        frames[PERM].push(vec![0; 50]);
        frames[FULL][0][37] = 1;
        assert!(align(&mut frames, [(SHORT, 0), (FULL, 1)], 0).is_err());

        let mut frames = vec![vec![]; PERM + 1];
        frames[SHORT].push(vec![0; SHORT_OUTPUT + 25]);
        frames[PERM].push(vec![0; 50]);
        frames[PERM][0][42] = 1;
        assert!(align(&mut frames, [(SHORT, 0), (FULL, 0)], 1).is_err());
    }

    #[test]
    fn leaf_selection_preserves_the_domain_and_paid_lanes() {
        let mut reduced = false;
        for signatures in 1..=4096 {
            let short = 92 * signatures;
            let full = 8 * signatures;
            let n = short + full;
            let all = Blocks::new(n, short, full);
            // Test in several positions relative to the stacking boundary.
            for dense in [75 * n, 132 * n + 1, 155 * n + 74] {
                let selected = all.for_leaf(n, short, dense);
                assert_eq!(selected.short & !all.short, 0);
                assert_eq!(selected.full & !all.full, 0);
                let shared = selected.short | selected.full;
                assert_eq!(shared & selected.sparse, 0);
                assert_eq!(selected.sparse & !n, 0);
                assert!(selected.short + selected.sparse <= short);
                assert_eq!(
                    shared_capacity(dense - selected.saved()),
                    shared_capacity(dense - all.saved())
                );
                reduced |= shared != all.short | all.full;
            }
        }
        assert!(reduced);
    }
}
