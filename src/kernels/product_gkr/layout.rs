//! The low rounds of a product tree stay inside aligned blocks. Store the
//! occupied blocks consecutively until those rounds have bound their last bit.
//! An omitted block has four constant-one child polynomials, hence contributes
//! zero to all four nonconstant message coefficients.
use super::{F128, Ones, SplitEq, coarsen, eq_table, next_level};

pub(crate) type Segments = Vec<(usize, Vec<F128>)>;

pub(super) struct Blocks {
    bits: usize,
    ids: Vec<usize>,
}

impl Blocks {
    fn find(segments: &[Segments; 2], mu: usize) -> Option<Self> {
        // A radix-four boundary keeps both children of every lower layer
        // within the block. A 256-leaf block is 4 KiB of field elements.
        let bits = mu.min(8) & !1;
        let size = 1 << bits;
        let extent = segments.iter().flatten().map(|(i, v)| i + v.len()).max()?;
        if extent <= size {
            return None;
        }
        let mut ids: Vec<_> = segments
            .iter()
            .flatten()
            .flat_map(|(i, v)| (i >> bits)..(i + v.len()).div_ceil(size))
            .collect();
        ids.sort_unstable();
        ids.dedup();
        (ids.len() * size <= extent / 2).then_some(Self { bits, ids })
    }

    fn index(&self, address: usize) -> usize {
        let block = self.ids.binary_search(&(address >> self.bits)).unwrap();
        (block << self.bits) | (address & ((1 << self.bits) - 1))
    }

    /// At the boundary there is one product, or four folded children, per
    /// occupied block. Restore their logical addresses before binding high bits.
    fn expand(&self, v: &[F128], width: usize) -> Vec<F128> {
        let count = self.ids.len().min(v.len().div_ceil(width));
        let mut out = vec![F128::ONE; width * (self.ids[count - 1] + 1)];
        for (&id, value) in self.ids.iter().zip(v.chunks(width)) {
            out[id * width..][..value.len()].copy_from_slice(value);
        }
        out
    }
}

pub(super) struct Layout {
    blocks: Option<Blocks>,
    packed_ones: [Ones; 2],
    logical_ones: [Ones; 2],
}

impl Layout {
    pub(super) fn new(mut segments: [Segments; 2], mu: usize) -> (Self, [Vec<F128>; 2]) {
        for side in &mut segments {
            side.retain(|(_, v)| !v.is_empty());
            side.sort_unstable_by_key(|(i, _)| *i);
        }
        let blocks = Blocks::find(&segments, mu);
        let mut layout = Self {
            blocks,
            packed_ones: Default::default(),
            logical_ones: Default::default(),
        };
        let mut sides = segments.into_iter().enumerate();
        let leaves = std::array::from_fn(|_| {
            let (side, runs) = sides.next().unwrap();
            let index = |i| layout.blocks.as_ref().map_or(i, |b| b.index(i));
            let len = runs.last().map_or(1, |(i, v)| index(*i) + v.len());
            let mut out = Vec::with_capacity(len.next_multiple_of(4));
            let mut end = 0;
            for (i, v) in runs {
                assert!(
                    i >= end && i + v.len() <= 1 << mu,
                    "overlapping or out-of-tree product leaves"
                );
                if end < i {
                    layout.logical_ones[side].push(end..i);
                }
                end = i + v.len();
                let dest = index(i);
                if out.len() < dest {
                    layout.packed_ones[side].push(out.len()..dest);
                    out.resize(dest, F128::ONE);
                }
                out.extend(v);
            }
            if out.is_empty() {
                out.push(F128::ONE);
            }
            out
        });
        (layout, leaves)
    }

    pub(super) fn layers(&self, leaves: [Vec<F128>; 2], mu: usize) -> [Vec<Vec<F128>>; 2] {
        let mut leaves = leaves.into_iter().enumerate();
        std::array::from_fn(|_| {
            let (side, mut values) = leaves.next().unwrap();
            let mut layers: Vec<_> = (0..=mu).map(|_| Vec::new()).collect();
            for level in (0..=mu).step_by(2) {
                if let Some(b) = &self.blocks
                    && level == b.bits
                {
                    values = b.expand(&values, 1);
                }
                if level + 2 <= mu {
                    let ones = self.ones(side, level + 2);
                    let parents = next_level(&values, &ones);
                    layers[level] = std::mem::replace(&mut values, parents);
                } else {
                    if level < mu {
                        layers[mu] = vec![values[0] * values.get(1).copied().unwrap_or(F128::ONE)];
                    }
                    layers[level] = values;
                    break;
                }
            }
            layers
        })
    }

    pub(super) fn ones(&self, side: usize, layer: usize) -> Ones {
        let packed = self.blocks.as_ref().is_some_and(|b| layer <= b.bits);
        let gaps = if packed {
            &self.packed_ones
        } else {
            &self.logical_ones
        };
        coarsen(&gaps[side], layer)
    }

    pub(super) fn block_rounds(&self, layer: usize, point: &[F128]) -> Option<BlockRounds<'_>> {
        let b = self.blocks.as_ref().filter(|b| layer <= b.bits)?;
        let low = b.bits - layer;
        let high = b
            .ids
            .iter()
            .map(|&id| crate::verifier::prover::eq_index(&point[low..], id))
            .collect();
        Some(BlockRounds {
            low,
            high,
            blocks: b,
            gaps: &self.logical_ones,
        })
    }
}

pub(super) struct BlockRounds<'a> {
    pub low: usize,
    high: Vec<F128>,
    blocks: &'a Blocks,
    gaps: &'a [Ones; 2],
}

impl BlockRounds<'_> {
    pub(super) fn equality(&self, low: &[F128]) -> SplitEq {
        let lo = eq_table(low);
        if lo.len() >= 8 {
            return SplitEq::from_tables(lo, self.high.clone(), vec![]);
        }
        // A vertical lane straddles blocks here. Supply its eight actual
        // weights, including the original high-coordinate factor of each block.
        let mut table: Vec<_> = self
            .high
            .iter()
            .flat_map(|&h| lo.iter().map(move |&l| h * l))
            .collect();
        table.resize(table.len().next_power_of_two().max(8), F128::ZERO);
        SplitEq::from_tables(table, vec![F128::ONE], vec![])
    }

    pub(super) fn expand(&self, trees: &mut [super::QuaternaryLayerState; 2]) {
        for (tree, gaps) in trees.iter_mut().zip(self.gaps) {
            tree.values = self.blocks.expand(&tree.values, 4);
            tree.ones = coarsen(gaps, self.blocks.bits);
        }
    }
}
