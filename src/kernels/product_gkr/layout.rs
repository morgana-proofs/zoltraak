//! Keep aligned occupied blocks consecutive while folding inside each block.
//! At a block boundary restore only its position inside the next occupied
//! block. The original logical index always determines the equality weight.
use super::{F128, Ones, SplitEq, coarsen, eq_table, next_level};

pub(crate) type Segments = Vec<(usize, Vec<F128>)>;

struct Grid {
    // Heights above the leaves. Both boundaries of a packed grid are even.
    start: usize,
    end: usize,
    // Logical block addresses; the final dense grid needs no translation.
    ids: Vec<usize>,
    // Where each block goes once its low coordinates have been folded.
    destinations: Vec<usize>,
    // Identity gaps in this grid's coordinates at its starting height.
    ones: [Ones; 2],
}

impl Grid {
    fn index(&self, i: usize) -> usize {
        if self.ids.is_empty() {
            return i;
        }
        let bits = self.end - self.start;
        let rank = self.ids.binary_search(&(i >> bits)).unwrap();
        (rank << bits) | (i & ((1 << bits) - 1))
    }

    fn expand(&self, v: &[F128], width: usize) -> Vec<F128> {
        let count = self.destinations.len().min(v.len().div_ceil(width));
        let mut out = vec![F128::ONE; width * (self.destinations[count - 1] + 1)];
        for (&i, values) in self.destinations.iter().zip(v.chunks(width)) {
            out[i * width..][..values.len()].copy_from_slice(values);
        }
        out
    }
}

pub(super) struct Layout {
    grids: Vec<Grid>,
}

impl Layout {
    pub(super) fn new(mut segments: [Segments; 2], mu: usize) -> (Self, [Vec<F128>; 2]) {
        for side in &mut segments {
            side.retain(|(_, v)| !v.is_empty());
            side.sort_unstable_by_key(|(i, _)| *i);
            let mut end = 0;
            for (i, v) in side {
                assert!(
                    end <= *i && *i <= (1usize << mu) && v.len() <= (1usize << mu) - *i,
                    "invalid product segment"
                );
                end = *i + v.len();
            }
        }
        let extent = segments
            .iter()
            .flatten()
            .map(|(i, v)| i + v.len())
            .max()
            .unwrap_or(1);
        let mut grids = Vec::new();
        let mut start = 0;
        loop {
            // Leaves use the 4 KiB blocks consumed by the existing kernels.
            // Beyond them, sixteen block roots suffice for two radix-four levels.
            let bits = (mu - start).min(if start == 0 { 8 } else { 4 }) & !1;
            let size = 1 << bits;
            let remaining = extent.div_ceil(1 << start);
            let mut ids = Vec::new();
            if bits != 0 && size <= remaining / 2 {
                for (i, v) in segments.iter().flatten() {
                    ids.extend((i >> (start + bits))..=(i + v.len() - 1) >> (start + bits));
                }
                ids.sort_unstable();
                ids.dedup();
                if ids.len() > remaining / (2 * size) {
                    ids.clear();
                }
            }
            let packed = !ids.is_empty();
            let mut grid = Grid {
                start,
                end: if packed { start + bits } else { mu },
                ids,
                destinations: vec![],
                ones: Default::default(),
            };
            grid.ones = segments.each_ref().map(|side| {
                let mut gaps = Vec::new();
                let mut end = 0;
                for (i, v) in side {
                    let a = grid.index(i >> start);
                    let b = grid.index((i + v.len() - 1) >> start) + 1;
                    if end < a {
                        gaps.push(end..a);
                    }
                    end = end.max(b);
                }
                gaps
            });
            grids.push(grid);
            if !packed {
                break;
            }
            start += bits;
        }
        for i in 1..grids.len() {
            let (before, after) = grids.split_at_mut(i);
            let g = before.last_mut().unwrap();
            g.destinations = g.ids.iter().map(|&id| after[0].index(id)).collect();
        }
        let leaves = segments.map(|side| {
            let index = |i| grids[0].index(i);
            let len = side.last().map_or(1, |(i, v)| index(*i) + v.len());
            let mut out = Vec::with_capacity(len.next_multiple_of(4));
            for (i, v) in side {
                out.resize(index(i), F128::ONE);
                out.extend(v);
            }
            if out.is_empty() {
                out.push(F128::ONE);
            }
            out
        });
        (Self { grids }, leaves)
    }

    pub(super) fn layers(&self, leaves: [Vec<F128>; 2], mu: usize) -> [Vec<Vec<F128>>; 2] {
        let mut leaves = leaves.into_iter().enumerate();
        std::array::from_fn(|_| {
            let (side, mut values) = leaves.next().unwrap();
            let mut layers: Vec<_> = (0..=mu).map(|_| Vec::new()).collect();
            let mut grid = 0;
            for level in (0..=mu).step_by(2) {
                if grid + 1 < self.grids.len() && level == self.grids[grid].end {
                    values = self.grids[grid].expand(&values, 1);
                    grid += 1;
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
        let grid = &self.grids[self.grids.partition_point(|g| g.end < layer)];
        coarsen(&grid.ones[side], layer - grid.start)
    }

    pub(super) fn block_rounds(&self, layer: usize, point: &[F128]) -> Vec<BlockRounds<'_>> {
        self.grids
            .windows(2)
            .filter(|grids| grids[0].end >= layer)
            .map(|grids| {
                let grid = &grids[0];
                let low = grid.end - layer;
                let high = grid
                    .ids
                    .iter()
                    .map(|&id| crate::verifier::prover::eq_index(&point[low..], id))
                    .collect();
                BlockRounds {
                    low,
                    high,
                    grid,
                    gaps: &grids[1].ones,
                }
            })
            .collect()
    }
}

pub(super) struct BlockRounds<'a> {
    pub low: usize,
    high: Vec<F128>,
    grid: &'a Grid,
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
            tree.values = self.grid.expand(&tree.values, 4);
            tree.ones.clone_from(gaps);
        }
    }
}
