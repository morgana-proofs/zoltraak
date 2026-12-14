use super::*;
use shape::{blocks, log, offset};
/// Pack ordinary per-instance frames into aligned dyadic tiles. Source offsets are in bits.
pub fn pack_frames(
    program: &Program,
    frames: &[Vec<Vec<u64>>],
    times: Vec<u32>,
) -> Result<(Header, Vec<u64>)> {
    pack(program, frames, times, 0, &[], 0)
}

/// Select the largest collection of available power-of-two blocks that
/// fits the given number of sparse calls. Each bit represents one block.
pub(crate) fn sparse_blocks(n: usize, mut sparse: usize) -> usize {
    let mut selected = 0;
    let mut blocks = n;
    while blocks != 0 {
        let size = 1 << blocks.ilog2();
        blocks -= size;
        if size <= sparse {
            selected += size;
            sparse -= size;
        }
    }
    selected
}

pub(crate) struct KeccakInputBlocks {
    /// The selected set bits of the Keccak instance count.
    pub instances: usize,
    /// Half-open ranges to materialize. The caller checks or aliases all omitted lanes.
    pub lanes: &'static [(usize, usize)],
}

const RECURSIVE_TILE_PRICE: usize = 192;

/// Room in the last PCS lane, capped at the current witness domain.
pub(crate) fn shared_capacity(live: usize) -> usize {
    let bits = log(live as u64);
    stack_words(live, bits.max(leanvm_verifier::MIN_STACKED_LOG)).min(1 << bits)
}

/// A recursive parent has to authenticate and evaluate every child descriptor.
/// Spend up to 192 zero words to remove one, within the existing PCS domain.
pub(crate) fn pack_recursive_frames(
    program: &Program,
    frames: &[Vec<Vec<u64>>],
    times: Vec<u32>,
    keccak_input: Option<KeccakInputBlocks>,
) -> Result<(Header, Vec<u64>)> {
    pack(program, frames, times, RECURSIVE_TILE_PRICE, keccak_input.as_slice(), 0)
}

/// The caller supplies the omitted endpoint tiles from existing bit columns.
/// Only independent columns get space and transpose jobs in the packed buffer.
pub(crate) fn pack_shared_frames(
    program: &Program,
    frames: &[Vec<Vec<u64>>],
    inputs: &[KeccakInputBlocks],
    shared_outputs: usize,
    recursive: bool,
) -> Result<(Header, Vec<u64>)> {
    let price = if recursive { RECURSIVE_TILE_PRICE } else { 0 };
    pack(program, frames, vec![], price, inputs, shared_outputs)
}

fn intervals(mut x: usize, end: usize) -> impl Iterator<Item = (usize, u8)> {
    std::iter::from_fn(move || {
        if x == end {
            return None;
        }
        let bits = (end - x).ilog2().min(x.trailing_zeros());
        let start = x;
        x += 1 << bits;
        Some((start, bits as u8))
    })
}

// Only a carry into a higher address bit can merge two existing tiles. Stop
// at a view boundary or when the remaining commitment space is exhausted.
fn padded_end(
    start: usize,
    end: usize,
    limit: usize,
    instances: usize,
    price: usize,
    spare: usize,
) -> usize {
    if price == 0 || end == limit {
        return end;
    }
    let mut best = end;
    let mut cost = price * intervals(start, end).count();
    let mut candidate = end;
    while candidate < limit {
        candidate += 1 << candidate.trailing_zeros();
        if candidate > limit || candidate - end > spare / instances {
            break;
        }
        let extra = (candidate - end) * instances;
        if extra >= cost {
            break;
        }
        let next_cost = extra + price * intervals(start, candidate).count();
        if next_cost < cost {
            best = candidate;
            cost = next_cost;
        }
    }
    best
}

fn pack(
    program: &Program,
    frames: &[Vec<Vec<u64>>],
    times: Vec<u32>,
    tile_price: usize,
    keccak_inputs: &[KeccakInputBlocks],
    shared_outputs: usize,
) -> Result<(Header, Vec<u64>)> {
    shape::ensure(
        frames.len() == program.components.len(),
        "tiled frame component count",
    )?;
    shape::ensure(program.input_bits <= 32, "tiled frame width")?;
    let width = 1usize << program.input_bits;
    let mut spare = 0;
    if tile_price != 0 {
        let live = program
            .components
            .iter()
            .zip(frames)
            .try_fold(0usize, |total, (c, rows)| {
                let words = rows
                    .first()
                    .map_or(0, Vec::len)
                    .checked_add(25 * usize::from(c.keccak))?;
                let mut used = words.checked_mul(rows.len())?;
                if c.keccak {
                    used = used.checked_sub(25 * shared_outputs)?;
                    for s in keccak_inputs {
                        let kept: usize = s.lanes.iter().map(|(lo, hi)| hi - lo).sum();
                        used = used.checked_sub((25 - kept) * s.instances)?;
                    }
                }
                total.checked_add(used)
            })
            .ok_or(crate::Error::Statement("tiled commitment size"))?;
        let capacity = if shared_outputs != 0 {
            // Small blocks may already have used some spare words to
            // save header entries. Never cross the next stacking lane.
            shared_capacity(live)
        } else {
            live.checked_next_power_of_two()
                .ok_or(crate::Error::Statement("tiled commitment size"))?
        };
        spare = capacity - live;
    }
    let mut tiles = Vec::new();
    let mut ymax = 0;
    let mut checkpoints = Vec::new();
    for (id, (c, rows)) in program.components.iter().zip(frames).enumerate() {
        let Some(first) = rows.first() else { continue };
        let n = rows.len();
        let words = first.len();
        shape::ensure(
            n <= u32::MAX as usize
                && rows.iter().all(|r| r.len() == words)
                && (!c.keccak || words == 50),
            "tiled frame shape",
        )?;
        ymax = ymax.max(log(n as u64));
        let ranges = if c.keccak {
            // The caller supplies the normal output/input frame. The private
            // checkpoint comes from the donor's no-cache twelve-round pass.
            shape::ensure(checkpoints.is_empty(), "multiple Keccak components")?;
            const BLOCK: usize = donor::witness::BLOCK;
            checkpoints = parallel::map_collect(n.div_ceil(BLOCK), |g| {
                let inputs = rows[g * BLOCK..]
                    .iter()
                    .take(BLOCK)
                    .map(|r| r[25..50].try_into().unwrap())
                    .collect::<Vec<[u64; 25]>>();
                donor::witness::block_lanes(crate::programs::keccak::HALF_ROUNDS, &inputs)
                    .split_off(25 * BLOCK)
            });
            keccak::STATES
                .map(|start| (start, keccak::BITS, View::Bit))
                .to_vec()
        } else if let Some(prefix) = c.boolean_words {
            let p = prefix as usize;
            shape::ensure(words >= p, "mixed frame word count")?;
            vec![(0, p * 64, View::Bit), (p * 64, words - p, View::Word)]
        } else {
            vec![(
                0,
                words
                    .checked_mul(if c.view == View::Bit { 64 } else { 1 })
                    .ok_or(crate::Error::Statement("tiled frame width"))?,
                c.view,
            )]
        };
        for (start, len, view) in ranges {
            shape::ensure(start + len <= width, "tiled frame width")?;
            if len == 0 {
                continue;
            }
            let shift = if view == View::Bit { 6 } else { 0 };
            let end = (start + len) >> shift;
            let start = start >> shift;
            let limit = if c.keccak || (view == View::Bit && c.boolean_words.is_some()) {
                end
            } else {
                width >> shift
            };
            let first_tile = tiles.len();
            for (b, _) in blocks(n as u64) {
                let instances = 1 << b;
                let padded = padded_end(start, end, limit, instances, tile_price, spare);
                spare -= (padded - end) * instances;
                let mut emit = |(x, a)| {
                    tiles.push(Tile {
                        component: id as u32,
                        local: Interval {
                            offset: (x << shift) as u64,
                            free_bits: a + shift as u8,
                        },
                        instance_bits: b as u8,
                        source_offset: 0,
                    });
                };
                if c.keccak && (start << shift) == keccak::OUTPUT && shared_outputs & instances != 0 {
                    continue;
                }
                if c.keccak
                    && (start << shift) == keccak::INPUT
                    && let Some(s) = keccak_inputs.iter().find(|s| s.instances & instances != 0)
                {
                    for &(lo, hi) in s.lanes {
                        intervals(start + lo, start + hi).for_each(&mut emit);
                    }
                } else {
                    intervals(start, padded).for_each(emit);
                }
            }
            // Preserve the canonical source order of the compact packer on ties.
            tiles[first_tile..]
                .sort_unstable_by_key(|t| (t.local.offset, std::cmp::Reverse(t.instance_bits)));
        }
    }
    let word_log = |t: &Tile| {
        u32::from(t.local.free_bits + t.instance_bits)
            - 6 * u32::from(program.components[t.component as usize].view_at(t.local.offset) == View::Bit)
    };
    tiles.sort_by_key(|t| std::cmp::Reverse(word_log(t)));
    let mut total = 0;
    for t in &mut tiles {
        t.source_offset = (total as u64) << 6;
        total += 1usize << word_log(t);
    }
    let word_bits = log(total as u64);
    let mut words = vec![0u64; stack_words(total, word_bits.max(leanvm_verifier::MIN_STACKED_LOG))];
    words.truncate(total);
    let mut rest = words.as_mut_slice();
    let mut jobs = Vec::new();
    let workers = parallel::num_threads();
    for t in &tiles {
        let (dst, tail) = rest.split_at_mut(1 << word_log(t));
        rest = tail;
        let n = 1usize << t.instance_bits;
        // Every chunk owns complete columns. Even the largest tile can be
        // transposed by several workers directly into the commitment buffer.
        let chunk = if workers == 1 { dst.len() } else { n.max(8192) };
        for (j, part) in dst.chunks_mut(chunk).enumerate() {
            jobs.push((t, j * chunk / n, part));
        }
    }
    parallel::chunks_mut(&mut jobs, 1, |_, job| {
        let (t, first, dst) = &mut job[0];
        let rows = &frames[t.component as usize];
        let n = 1usize << t.instance_bits;
        let y = offset(rows.len() as u64, t.instance_bits as usize) as usize;
        let x = t.local.offset as usize;
        let component = &program.components[t.component as usize];
        if component.view_at(t.local.offset) == View::Word {
            let x = x - 63 * component.boolean_words.unwrap_or(0) as usize + *first;
            let live = rows[0].len().saturating_sub(x);
            for (j, col) in dst.chunks_exact_mut(n).take(live).enumerate() {
                for (d, row) in col.iter_mut().zip(&rows[y..y + n]) {
                    *d = row[x + j];
                }
            }
        } else if component.keccak && x & !((1 << 11) - 1) == keccak::MIDDLE {
            let lane = (x - keccak::MIDDLE) / 64 + *first;
            pack_bits(dst, n, |i, j| {
                let i = y + i;
                let block = donor::witness::BLOCK;
                checkpoints[i / block][(lane + j) * block + i % block]
            });
        } else {
            let lane = if component.keccak {
                if x >= keccak::OUTPUT {
                    (x - keccak::OUTPUT) / 64
                } else {
                    25 + (x - keccak::INPUT) / 64
                }
            } else {
                x / 64
            } + *first;
            let live = (dst.len() / n).min(rows[0].len().saturating_sub(lane));
            pack_bits(&mut dst[..live * n], n, |i, j| rows[y + i][lane + j]);
        }
    });
    if program.profile.boolean == BooleanBackend::Rmfe16 {
        ymax = ymax.max(4);
    }
    Ok((
        Header {
            word_bits: word_bits as u8,
            instance_bits: ymax as u8,
            tiles,
            final_times: times,
        },
        words,
    ))
}

/// A tile has one output word per instance per input lane. For large tiles,
/// transpose a cache line of adjacent instance words together, keeping the
/// same source frames hot across lanes and writing each output line in full.
fn pack_bits(dst: &mut [u64], n: usize, read: impl Fn(usize, usize) -> u64) {
    match n / 64 {
        0 => {
            for (j, lane) in dst.chunks_exact_mut(n).enumerate() {
                let mut plane = [0; 64];
                for (i, w) in plane[..n].iter_mut().enumerate() {
                    *w = read(i, j);
                }
                donor::__generic::transpose64(&mut plane);
                for (d, bits) in lane.iter_mut().zip(plane.chunks_exact(64 / n)) {
                    *d = bits
                        .iter()
                        .enumerate()
                        .fold(0, |w, (b, v)| w | (v << (b * n)));
                }
            }
        }
        1 => pack_full::<1>(dst, n, read),
        2 => pack_full::<2>(dst, n, read),
        4 => pack_full::<4>(dst, n, read),
        _ => pack_full::<8>(dst, n, read),
    }
}

fn pack_full<const GROUPS: usize>(dst: &mut [u64], n: usize, read: impl Fn(usize, usize) -> u64) {
    for first in (0..n).step_by(64 * GROUPS) {
        for (j, lane) in dst.chunks_exact_mut(n).enumerate() {
            let planes: [[u64; 64]; GROUPS] = std::array::from_fn(|g| {
                let mut plane = std::array::from_fn(|i| read(first + 64 * g + i, j));
                donor::__generic::transpose64(&mut plane);
                plane
            });
            for (bit, col) in lane.chunks_exact_mut(n / 64).enumerate() {
                let line = std::array::from_fn::<_, GROUPS, _>(|g| planes[g][bit]);
                col[first / 64..][..GROUPS].copy_from_slice(&line);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn coalescing_preserves_mixed_frames_and_stays_in_the_compact_domain() {
        let program = Program {
            profile: Profile::default(),
            entry: 0,
            input_bits: 10,
            output_bits: 0,
            tuple_words: 2,
            components: [(View::Bit, None), (View::Bit, Some(2)), (View::Word, None)]
                .map(|(view, boolean_words)| Component {
                    view,
                    boolean_words,
                    keccak: false,
                    slots: [0, 0],
                })
                .to_vec(),
            tensor: vec![],
        };
        let frames: Vec<Vec<Vec<_>>> = [13, 9, 7]
            .into_iter()
            .map(|n| {
                (0..n)
                    .map(|i| {
                        (0..13)
                            .map(|j| (1u64 + i + 17 * j).wrapping_mul(0xc36b778c792abd23))
                            .collect()
                    })
                    .collect()
            })
            .collect();
        let (compact, live) = pack_frames(&program, &frames, vec![]).unwrap();
        let (padded, source) = pack_recursive_frames(&program, &frames, vec![], None).unwrap();
        assert!(padded.tiles.len() < compact.tiles.len());
        assert!(source.len() > live.len());
        assert_eq!(padded.word_bits, compact.word_bits);
        let mut seen = [0; 3];
        for t in padded.tiles {
            let c = t.component as usize;
            let n = 1 << t.instance_bits;
            let y = offset(frames[c].len() as u64, t.instance_bits as usize) as usize;
            let prefix = program.components[c].boolean_words.unwrap_or(0) as usize;
            for j in 0..1 << t.local.free_bits {
                let x = t.local.offset as usize + j;
                for i in 0..n {
                    let addr = t.source_offset as usize + j * n + i;
                    let row = &frames[c][y + i];
                    let (actual, expected) = match program.components[t.component as usize].view_at(t.local.offset) {
                        View::Bit => (
                            source[addr / 64] >> (addr % 64) & 1,
                            row.get(x / 64).map(|v| v >> (x % 64) & 1),
                        ),
                        View::Word => (source[(t.source_offset as usize >> 6) + j * n + i], row.get(x - 63 * prefix).copied()),
                    };
                    assert_eq!(actual, expected.unwrap_or(0));
                    seen[c] += usize::from(expected.is_some());
                }
            }
        }
        assert_eq!(seen, [13 * 13 * 64, 9 * (2 * 64 + 11), 7 * 13]);
        // Near a power of two the width that would save a descriptor may be unaffordable.
        assert_eq!(padded_end(0, 7, 16, 8, 192, 7), 7);
        assert_eq!(padded_end(0, 7, 16, 8, 192, 8), 8);
    }

    #[test]
    fn packed_lanes_keep_the_instance_low_bit_order() {
        let read =
            |i: usize, j: usize| (i as u64 + 31 * j as u64 + 1).wrapping_mul(0xbebcd143a271945b);
        for bits in 0..=11 {
            let n = 1 << bits;
            let mut actual = vec![u64::MAX; 3 * n];
            pack_bits(&mut actual, n, read);
            for (j, lane) in actual.chunks_exact(n).enumerate() {
                for bit in 0..64 {
                    for i in 0..n {
                        let b = bit * n + i;
                        assert_eq!(lane[b / 64] >> (b % 64) & 1, read(i, j) >> bit & 1);
                    }
                }
            }
        }
    }
}
