use super::*;
use shape::{blocks, log, offset};
/// Pack ordinary per-instance frames into aligned dyadic tiles. Source offsets
/// are in bits for Boolean frames and in words for native frames.
pub fn pack_frames(
    program: &Program,
    frames: &[Vec<Vec<u64>>],
    times: Vec<u32>,
) -> Result<(Header, Vec<u64>)> {
    shape::ensure(
        frames.len() == program.components.len(),
        "tiled frame component count",
    )?;
    shape::ensure(program.input_bits <= 32, "tiled frame width")?;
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
            keccak::STATES.map(|start| (start, keccak::BITS)).to_vec()
        } else {
            vec![(
                0,
                words
                    .checked_mul(if c.view == View::Bit { 64 } else { 1 })
                    .ok_or(crate::Error::Statement("tiled frame width"))?,
            )]
        };
        for (start, width) in ranges {
            shape::ensure(
                start + width <= 1usize << program.input_bits,
                "tiled frame width",
            )?;
            for (a, x) in blocks(width as u64) {
                for (b, _) in blocks(n as u64) {
                    tiles.push(Tile {
                        view: c.view,
                        component: id as u32,
                        local: Interval {
                            offset: start as u64 + x,
                            free_bits: a as u8,
                        },
                        instance_bits: b as u8,
                        source_offset: 0,
                    });
                }
            }
        }
    }
    let word_log = |t: &Tile| {
        u32::from(t.local.free_bits + t.instance_bits) - 6 * u32::from(t.view == View::Bit)
    };
    tiles.sort_by_key(|t| std::cmp::Reverse(word_log(t)));
    let mut total = 0;
    for t in &mut tiles {
        t.source_offset = (total as u64) << if t.view == View::Bit { 6 } else { 0 };
        total += 1usize << word_log(t);
    }
    let mut words = vec![0u64; total];
    let mut rest = words.as_mut_slice();
    for t in &tiles {
        let (dst, tail) = rest.split_at_mut(1 << word_log(t));
        rest = tail;
        let rows = &frames[t.component as usize];
        let n = 1 << t.instance_bits;
        let y = offset(rows.len() as u64, t.instance_bits as usize) as usize;
        let x = t.local.offset as usize;
        let component = &program.components[t.component as usize];
        if t.view == View::Word {
            for (j, col) in dst.chunks_exact_mut(n).enumerate() {
                for (d, row) in col.iter_mut().zip(&rows[y..y + n]) {
                    *d = row[x + j];
                }
            }
        } else if component.keccak && x & !((1 << 11) - 1) == keccak::MIDDLE {
            let lane = (x - keccak::MIDDLE) / 64;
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
            };
            pack_bits(dst, n, |i, j| rows[y + i][lane + j]);
        }
    }
    if program.profile.boolean == BooleanBackend::Rmfe16 {
        ymax = ymax.max(4);
    }
    Ok((
        Header {
            word_bits: log(words.len() as u64) as u8,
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
