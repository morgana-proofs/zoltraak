//! Project packed bit columns at each tile's word point. As in the PCS
//! opening, a single byte-column fold consumes up to 1,024 packed words.
use super::*;
use crate::kernels::packed::{BitColumnWeights, eq_prefix};
use primitives::field::{F128x8, xor_into8};
use std::collections::HashMap;

type Slices = [F128; 64];

pub(super) fn add_scaled(dst: &mut [F128], src: &[F128], scale: F128) {
    debug_assert_eq!(dst.len(), src.len());
    debug_assert!(dst.len().is_multiple_of(8));
    let pairs = dst
        .as_chunks_mut::<8>()
        .0
        .iter_mut()
        .zip(src.as_chunks::<8>().0);
    if scale == F128::ONE {
        for (out, v) in pairs {
            xor_into8(out, v);
        }
    } else {
        let weight = F128x8::splat(scale);
        for (out, v) in pairs {
            xor_into8(out, &(F128x8::from_array(v) * weight).to_array());
        }
    }
}
/// For each aligned tile, integrate its high coordinates and retain every
/// bit in a group of adjacent words. Later sumcheck challenges bind that group.
pub(super) fn projections<const LANES: usize>(
    stack: &[F64],
    bases: &[usize],
    points: &[&[F128]],
) -> Vec<[Slices; LANES]> {
    let words: &[u64] = primitives::cast_slice(stack);
    let mut indices = HashMap::new();
    let mut map_points = Vec::new();
    let mut jobs = Vec::new();
    let mut highs = Vec::with_capacity(points.len());
    for (tile, (&base, &point)) in bases.iter().zip(points).enumerate() {
        // Keccak's 256-word projection per tile, the PCS's 1,024-word
        // projection when one map covers the whole opening.
        let chunk_bits = if points.len() == 1 { 10 } else { 8 };
        let (low, high) = point.split_at(point.len().min(chunk_bits));
        let size = 1 << low.len();
        let live = words
            .len()
            .saturating_sub(base)
            .div_ceil(LANES)
            .min(1 << point.len());
        let blocks = live.div_ceil(size);
        highs.push(eq_prefix(high, blocks));
        if live == 0 {
            continue;
        }
        let map = *indices.entry(low).or_insert_with(|| {
            map_points.push(low);
            map_points.len() - 1
        });
        // Keep the field partials private over several consecutive blocks.
        for first in (0..blocks).step_by(8) {
            let start = first * size;
            let len = (live - start).min(8 * size);
            let src = &words[base + LANES * start..];
            jobs.push((tile, map, first, &src[..src.len().min(LANES * len)]));
        }
    }
    let maps = parallel::map_collect(map_points.len(), |i| {
        let mut weights = primitives::multilinear::eq_table_serial(map_points[i]);
        weights.resize(weights.len().max(64), F128::ZERO);
        BitColumnWeights::new(&weights)
    });
    let partials = parallel::map_collect(jobs.len(), |i| {
        let (tile, map, first, words) = jobs[i];
        let low = map_points[map];
        let fold = &maps[map];
        let mut out = [[F128::ZERO; 64]; LANES];
        for (offset, block) in words.chunks(LANES << low.len()).enumerate() {
            let mass = highs[tile][first + offset];
            for (lane, sums) in out.iter_mut().enumerate() {
                let v = match low.len() {
                    0..=6 => fold.fold_interleaved::<8, LANES>(block, lane),
                    7 => fold.fold_interleaved::<16, LANES>(block, lane),
                    8 => fold.fold_interleaved::<32, LANES>(block, lane),
                    9 => fold.fold_interleaved::<64, LANES>(block, lane),
                    10 => fold.fold_interleaved::<128, LANES>(block, lane),
                    _ => unreachable!(),
                };
                add_scaled(sums, &v, mass);
            }
        }
        out
    });
    let mut out = vec![[[F128::ZERO; 64]; LANES]; points.len()];
    for ((tile, ..), sums) in jobs.into_iter().zip(partials) {
        for (dst, src) in out[tile].iter_mut().zip(&sums) {
            add_scaled(dst, src, F128::ONE);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn column_projections_match_the_pcs_reference_on_partial_and_absent_tiles() {
        let stack: Vec<_> = (0..2659u64)
            .map(|i| F64((71 + i).wrapping_mul(0x9e3779b97f4a7c15)))
            .collect();
        let p: Vec<_> = (0..12).map(|i| F128::new(11 * i, 3 + i)).collect();
        let sizes = [0, 3, 6, 7, 8, 9, 10, 12, 10, 10];
        let points = sizes.map(|h| &p[..h]);
        let bases = [0, 8, 64, 128, 256, 512, 1024, 0, 2048, 3072];
        for (([slices], base), q) in projections::<1>(&stack, &bases, &points)
            .into_iter()
            .zip(bases)
            .zip(points)
        {
            let eq = eq_table(q);
            let words = stack.get(base..).unwrap_or_default();
            let n = eq.len().min(words.len());
            assert_eq!(
                slices,
                pcs::ring_switch::fold_1b_rows(&words[..n], &eq[..n])
            );
        }
    }
}
