//! Generate the same suffix tree as the circuit, expanding a node on its first
//! descendant lookup. Its two child weights share one field multiplication.
use super::*;
use crate::{Error, Result, transcript::ZERO};
use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Copy)]
struct Cell {
    value: E,
    reads: u32,
}
impl Cell {
    fn new(value: E) -> Self {
        Self { value, reads: 0 }
    }
}

struct SuffixTree<'a> {
    point: &'a [E],
    nodes: BTreeMap<usize, Cell>,
    splits: [u64; W],
}
impl<'a> SuffixTree<'a> {
    fn new(point: &'a [E]) -> Self {
        Self {
            point,
            nodes: BTreeMap::from([(1, Cell::new(ONE))]),
            splits: [0; W],
        }
    }

    fn cell(&mut self, pos: usize) -> Result<&mut Cell> {
        if pos == 0 || pos >= 2 << self.point.len() {
            return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "tiling suffix address outside chunk"));
        }
        if !self.nodes.contains_key(&pos) {
            let parent = pos / 2;
            let value = self.cell(parent)?.value;
            let depth = parent.ilog2() as usize;
            let hi = value * self.point[self.point.len() - 1 - depth];
            self.nodes.insert(2 * parent, Cell::new(value + hi));
            self.nodes.insert(2 * parent + 1, Cell::new(hi));
            self.splits[depth] += 1;
        }
        Ok(self.nodes.get_mut(&pos).unwrap())
    }

    fn frames(&self, args: &[u64], kernels: &[Kernel], out: &mut [Vec<Vec<u64>>]) -> Result<()> {
        let (frame, _) = kernels[CHUNK - ROOT].run(args, &self.splits, |_, _| unreachable!())?;
        frame.emit(CHUNK, out);
        let mut counters = [0u64; W];
        for (&pos, cell) in &self.nodes {
            let expanded = self.nodes.contains_key(&(2 * pos));
            if pos != 1 && !expanded {
                continue;
            }
            let depth = pos.ilog2() as usize;
            let args = [tree::key(args, depth, pos), cell.value.c0, cell.value.c1];
            let mut advice = vec![u64::from(cell.reads)];
            let id = if expanded {
                let r = self.point[self.point.len() - 1 - depth];
                advice.extend([r.c0, r.c1, counters[depth]]);
                counters[depth] += 1;
                let mut mask = 0;
                for j in 0..2 {
                    let child = 2 * pos + j;
                    if self.nodes.contains_key(&(2 * child)) {
                        mask |= 1 << j;
                    } else {
                        advice.push(u64::from(self.nodes[&child].reads));
                    }
                }
                SPLIT + mask
            } else {
                LEAF
            };
            let (frame, _) = kernels[id - ROOT].run(&args, &advice, |_, _| unreachable!())?;
            frame.emit(id, out);
        }
        Ok(())
    }
}

pub(super) struct Tables<'a> {
    suffixes: Vec<[Vec<SuffixTree<'a>>; 4]>,
    matched: HashMap<[usize; 4], Cell>,
}
impl<'a> Tables<'a> {
    pub fn new(l: Layout, axes: &'a [[Vec<E>; 4]]) -> Self {
        let mut matched = HashMap::new();
        let mut suffixes = Vec::new();
        for (q, points) in axes.iter().enumerate() {
            suffixes.push(std::array::from_fn(|axis| {
                let p = &points[axis];
                (0..lengths(l)[axis].div_ceil(W))
                    .map(|j| SuffixTree::new(&p[(W * j).min(p.len())..(W * (j + 1)).min(p.len())]))
                    .collect()
            }));
            let basis = crate::verifier::tiling_basis(&points[3][..6]);
            matched.insert([q, 6, 0, 0], Cell::new(basis));
            for (a, max, rows) in [
                (4, Y, vec![0, 6]),
                (5, l.x, (0..= (points[1].len() + 6).min(points[3].len())).collect()),
            ] {
                let axis = usize::from(a == 4);
                for row in rows {
                    let mut v = ONE;
                    for i in 0..=max {
                        matched.insert([q, a, row, i], Cell::new(v));
                        v *= ONE
                            + points[axis].get(i).copied().unwrap_or(ZERO)
                            + points[3].get(row + i).copied().unwrap_or(ZERO);
                    }
                }
            }
        }
        Self { suffixes, matched }
    }

    pub fn read(&mut self, key: [usize; 4]) -> Result<[u64; 3]> {
        let [q, axis, j, pos] = key;
        let cell = if axis < 4 {
            self.suffixes[q][axis][j].cell(pos)?
        } else {
            self.matched
                .get_mut(&key)
                .ok_or(Error::must_not_happen(crate::ErrorPath::Aggregation, "uninitialized matched tiling cell"))?
        };
        let prev = cell.reads;
        cell.reads = prev
            .checked_add(1)
            .ok_or(Error::must_not_happen(crate::ErrorPath::Aggregation, "tiling cell read count"))?;
        Ok([
            u64::from(prev) | (u64::from(cell.reads) << 32),
            cell.value.c0,
            cell.value.c1,
        ])
    }

    pub fn matched_reads(&self, key: [usize; 4]) -> u64 {
        u64::from(self.matched[&key].reads)
    }

    pub fn chunk_frames(
        &self,
        args: &[u64],
        kernels: &[Kernel],
        out: &mut [Vec<Vec<u64>>],
    ) -> Result<()> {
        self.suffixes[args[1] as usize][args[2] as usize][args[3] as usize]
            .frames(args, kernels, out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transcript::eq_kernel;

    #[test]
    fn shared_suffixes_expand_once_and_match_independent_tables() {
        let points: Vec<_> = (0..W)
            .map(|j| E::new(91 + j as u64, 13 * j as u64))
            .collect();
        for n in 0..=W {
            let mut tree = SuffixTree::new(&points[..n]);
            let last = (2 << n) - 1;
            let _ = tree.cell(last).unwrap();
            let _ = tree.cell(last).unwrap();
            assert_eq!(tree.nodes.len(), 1 + 2 * n);
            assert_eq!(tree.splits.iter().sum::<u64>(), n as u64);
            for depth in 0..=n {
                let expected = eq_kernel(&points[n - depth..n]);
                for (i, e) in expected.into_iter().enumerate() {
                    assert_eq!(tree.cell((1 << depth) + i).unwrap().value, e);
                }
            }
            assert_eq!(tree.splits.iter().sum::<u64>(), (1 << n) - 1);
            assert!(tree.cell(last + 1).is_err());
        }
    }
}
