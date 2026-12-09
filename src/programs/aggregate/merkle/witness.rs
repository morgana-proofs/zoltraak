use super::*;
use crate::programs::aggregate::permutation_frame;
use crate::{Digest, Error, Result, verifier::whir_trace::Level};
use leanvm_verifier::MerklePath;

struct Node {
    pos: u64,
    digest: [u64; 4],
    // This opening supplies the sibling if only one child was queried.
    query: usize,
}

fn rank(depth: u32) -> u64 {
    (1u64 << depth) - 1
}

// Split repeated queries evenly so their maximum rank grows logarithmically.
fn split_queries(n: usize, depth: u32, leaves: &mut Vec<u64>, forks: &mut Vec<u64>) {
    if n == 1 {
        leaves.push(rank(depth));
    } else {
        forks.push(rank(depth));
        split_queries(n / 2, depth + 1, leaves, forks);
        split_queries(n - n / 2, depth + 1, leaves, forks);
    }
}

impl Rows {
    pub(in crate::programs::aggregate) fn level_frames(
        &self,
        out: &mut [Vec<Vec<u64>>],
        child: usize,
        level: usize,
        trace: &Level,
        paths: &[MerklePath],
    ) -> Result<()> {
        let block = 1u64
            .checked_shl(trace.depth as u32)
            .ok_or(Error::must_not_happen(crate::ErrorPath::Aggregation, "Merkle tree depth"))?;
        if paths.is_empty()
            || child > u32::MAX as usize
            || level >= 1 << LEVEL_BITS
            || trace.depth > usize::from(64 - POSITION_SHIFT)
            || paths.len() != trace.queries.len()
            || paths.iter().any(|p| p.siblings.len() != trace.depth)
            || trace.queries.iter().any(|&i| i >= block)
            || trace.depth + paths.len().next_power_of_two().ilog2() as usize >= 64
        {
            return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "recursive Merkle query shape"));
        }
        let key = [child as u64, level as u64];
        let branch_prefix = key[0] | (key[1] << CHILD_BITS);
        let ty = usize::from(level != 0);
        let ab: Vec<_> = trace
            .rounds
            .iter()
            .flatten()
            .flat_map(|e| [e.c0, e.c1])
            .collect();
        let mut indices: Vec<_> = (0..paths.len()).collect();
        indices.sort_unstable_by_key(|&j| (trace.queries[j], j));
        let mut nodes = Vec::new();
        for group in indices.chunk_by(|&i, &j| trace.queries[i] == trace.queries[j]) {
            let first = group[0];
            let idx = trace.queries[first];
            let pos = block | idx;
            let mut ranks = Vec::with_capacity(group.len());
            let mut forks = Vec::new();
            split_queries(group.len(), trace.depth as u32, &mut ranks, &mut forks);
            let mut digest = [0; 4];
            for (&j, r) in group.iter().zip(ranks) {
                let args = [&key[..], &[j as u64, idx, block], &ab, &[r]].concat();
                let row: Vec<_> = paths[j].leaf.iter().map(|v| v.0).collect();
                let mut hash = [0; 4];
                let (frame, _) = self.rows[ty].run(&args, &row, |id, w| {
                    let v = permutation_frame(out, id, w)?;
                    hash.copy_from_slice(&v[..4]);
                    Ok(v)
                })?;
                if j != first && digest != hash {
                    return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "conflicting Merkle rows"));
                }
                digest = hash;
                frame.emit(BASE + ty, out);
            }
            for r in forks {
                let args = [&key[..], &[pos, r], &digest].concat();
                let (frame, _) = self.fork.run(&args, &[], |_, _| unreachable!())?;
                frame.emit(FORK, out);
            }
            nodes.push(Node {
                pos,
                digest,
                query: first,
            });
        }
        for height in 0..trace.depth {
            let mut parents = Vec::with_capacity(nodes.len());
            for siblings in nodes.chunk_by(|a, b| a.pos >> 1 == b.pos >> 1) {
                let first = &siblings[0];
                let pos = first.pos >> 1;
                let (mask, lo, hi) = if let [lo, hi] = siblings {
                    (3, lo.digest, hi.digest)
                } else {
                    let sibling = Digest(paths[first.query].siblings[height]).words();
                    if first.pos & 1 == 0 {
                        (1, first.digest, sibling)
                    } else {
                        (2, sibling, first.digest)
                    }
                };
                let packed = branch_prefix | (pos << POSITION_SHIFT);
                let args = [&[packed, rank(pos.ilog2())][..], &lo, &hi].concat();
                let (frame, val) = self.branches[mask - 1]
                    .run(&args, &[], |id, w| permutation_frame(out, id, w))?;
                frame.emit(LEFT + mask - 1, out);
                parents.push(Node {
                    pos,
                    digest: val.try_into().unwrap(),
                    query: first.query,
                });
            }
            nodes = parents;
        }
        if !matches!(&nodes[..], [node] if node.pos == 1 && node.digest == trace.root.words()) {
            return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "recursive Merkle root"));
        }
        Ok(())
    }
}
