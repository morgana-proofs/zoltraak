use super::{W, lengths};
use crate::E;
use crate::description::WordSource;
use crate::programs::aggregate::{
    field::{Builder, Expr, encode},
    fold::Layout,
};

// A chunk of W coordinates uses one-based heap indices below 2^(W+1).
pub(super) const INDEX_BITS: usize = W + 1;
pub(super) const PER_WORD: usize = u64::BITS as usize / INDEX_BITS;

pub(super) fn chunks(l: Layout) -> impl Iterator<Item = (usize, usize)> {
    lengths(l)
        .into_iter()
        .enumerate()
        .flat_map(|(axis, width)| (0..width.div_ceil(W)).map(move |chunk| (axis, chunk)))
}

fn in_chunk(bits: usize, chunk: usize) -> usize {
    bits.saturating_sub(chunk * W).min(W)
}

pub(in crate::programs::aggregate) enum Width<'a> {
    Fixed(usize),
    Selected(&'a [Expr]),
}
impl Width<'_> {
    fn power(&self, chunk: usize) -> Expr {
        let power = |bits| 1u64 << in_chunk(bits, chunk);
        match self {
            Self::Fixed(bits) => Expr::lit(E::new(power(*bits), 0)),
            Self::Selected(flags) => encode(flags, power),
        }
    }
}

/// Admissibility establishes that each chunk of the offset is aligned at its free
/// width and zero above its actual width. For n live bits and u free bits,
/// heap_index * 2^u = 2^n XOR offset_chunk. Even a malformed W+1 bit index
/// has a product of at most 2W+1 bits, so this is an unreduced shift.
pub(in crate::programs::aggregate) fn certify(
    b: &mut Builder,
    offsets: [&[Expr]; 4],
    widths: [Width; 4],
    free: [Width; 4],
) -> Vec<WordSource> {
    let chunks: Vec<_> = offsets
        .iter()
        .enumerate()
        .flat_map(|(a, bits)| {
            bits.chunks(W)
                .enumerate()
                .map(move |(j, part)| (a, j, part))
        })
        .collect();
    let packed = b.advice(chunks.len().div_ceil(PER_WORD));
    let number = |bits: &[Expr]| encode(bits, |i| 1 << i);
    for (word, group) in packed.iter().zip(chunks.chunks(PER_WORD)) {
        let bits = b.bits(word, group.len() * INDEX_BITS);
        for (&(axis, j, offset), index) in group.iter().zip(bits.chunks_exact(INDEX_BITS)) {
            b.assert_product(
                number(index),
                free[axis].power(j),
                widths[axis].power(j).add(&number(offset)),
            );
        }
    }
    packed
}

#[cfg(feature = "prover")]
pub(in crate::programs::aggregate) fn pack(
    l: Layout,
    header: &crate::verifier::Header,
    tile: &crate::verifier::Tile,
    count: u32,
    view: crate::verifier::View,
) -> Vec<u64> {
    use crate::verifier::{View, shape::offset};
    let a = usize::from(tile.local.free_bits);
    let b = usize::from(tile.instance_bits);
    let d = usize::from(header.word_bits) + 6;
    let shift = 6 * usize::from(view == View::Word);
    let widths = [l.x, usize::from(header.instance_bits), l.z, d];
    let free = [a, b, 0, a + b + shift];
    let offsets = [
        tile.local.offset,
        offset(u64::from(count), b),
        u64::from(tile.component),
        tile.source_offset,
    ];
    let mut words = vec![0; chunks(l).count().div_ceil(PER_WORD)];
    for (i, (axis, j)) in chunks(l).enumerate() {
        let part = offsets[axis] >> (j * W) & ((1 << W) - 1);
        let index = ((1 << in_chunk(widths[axis], j)) ^ part) >> in_chunk(free[axis], j);
        words[i / PER_WORD] |= index << (INDEX_BITS * (i % PER_WORD));
    }
    words
}
