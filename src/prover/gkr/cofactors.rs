//! Factor a public quadratic form by shared operands, independent of the circuit's function.

use super::operands::Operand;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

#[derive(Clone, Copy)]
pub struct Edge {
    pub other: usize,
    pub weight: usize,
}
pub const ABSENT: Edge = Edge {
    other: 1,
    weight: usize::MAX,
};

pub struct Tile {
    pub pivot: usize,
    pub terms: Vec<[Edge; 8]>,
}

// Only the GFNI skip path reads these tiles; other kernels use the edge cofactors.
#[cfg_attr(not(target_feature = "gfni"), allow(dead_code))]
pub struct CycleTile {
    pub sources: Vec<[usize; 8]>,
    pub weights: Vec<[usize; 8]>,
}

// A path is a cycle with a zero closing edge. Normalize short degree-two components so
// the donor's cofactor formula has constant local indices, independent of public wire IDs.
fn short_cycles(
    edges: &[(usize, usize, usize)],
    adjacent: &[Vec<usize>],
    active: &mut [bool],
) -> Vec<CycleTile> {
    let mut seen = vec![false; adjacent.len()];
    let mut by_length = BTreeMap::<usize, Vec<(Vec<usize>, Vec<usize>)>>::new();
    for first in 0..adjacent.len() {
        if seen[first] || adjacent[first].is_empty() {
            continue;
        }
        let mut pending = vec![first];
        let mut vertices = Vec::new();
        while let Some(v) = pending.pop() {
            if seen[v] {
                continue;
            }
            seen[v] = true;
            vertices.push(v);
            for &i in &adjacent[v] {
                let (a, b, _) = edges[i];
                let other = if a == v { b } else { a };
                if !seen[other] {
                    pending.push(other);
                }
            }
        }
        let degree = |v: usize| {
            adjacent[v]
                .iter()
                .map(|&i| if edges[i].0 == edges[i].1 { 2 } else { 1 })
                .sum::<usize>()
        };
        if vertices.len() > 8 || vertices.iter().any(|&v| degree(v) > 2) {
            continue;
        }
        let start = vertices
            .iter()
            .copied()
            .filter(|&v| degree(v) == 1)
            .min()
            .unwrap_or_else(|| *vertices.iter().min().unwrap());
        let (mut order, mut weights) = (Vec::new(), Vec::new());
        let (mut v, mut previous) = (start, usize::MAX);
        loop {
            order.push(v);
            let Some(&i) = adjacent[v].iter().find(|&&i| i != previous) else {
                weights.push(usize::MAX);
                break;
            };
            active[i] = false;
            let (a, b, weight) = edges[i];
            weights.push(weight);
            v = if a == v { b } else { a };
            if v == start {
                break;
            }
            previous = i;
        }
        debug_assert_eq!(order.len(), vertices.len());
        debug_assert_eq!(order.len(), weights.len());
        by_length
            .entry(order.len())
            .or_default()
            .push((order, weights));
    }
    let mut tiles = Vec::new();
    for (n, cycles) in by_length {
        for chunk in cycles.chunks(8) {
            tiles.push(CycleTile {
                sources: (0..n)
                    .map(|j| std::array::from_fn(|k| chunk.get(k).map_or(1, |c| c.0[j])))
                    .collect(),
                weights: (0..n)
                    .map(|j| std::array::from_fn(|k| chunk.get(k).map_or(usize::MAX, |c| c.1[j])))
                    .collect(),
            });
        }
    }
    tiles
}

pub fn compile(views: &[Vec<Operand>; 3], pool: usize) -> (Vec<Tile>, Vec<CycleTile>) {
    let mut edges = Vec::new();
    let mut adjacent = vec![Vec::new(); pool];
    for (weight, (a, b)) in views[0].iter().zip(&views[1]).enumerate() {
        if a.source == 1 || b.source == 1 {
            continue;
        }
        let index = edges.len();
        edges.push((a.source, b.source, weight));
        adjacent[a.source].push(index);
        if a.source != b.source {
            adjacent[b.source].push(index);
        }
    }
    let mut active = vec![true; edges.len()];
    let cycles = if cfg!(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "gfni"
    )) {
        short_cycles(&edges, &adjacent, &mut active)
    } else {
        Vec::new()
    };
    let mut degrees = adjacent
        .iter()
        .map(|es| es.iter().filter(|&&i| active[i]).count())
        .collect::<Vec<_>>();
    let mut heap = degrees
        .iter()
        .enumerate()
        .filter(|&(_, &n)| n > 0)
        .map(|(v, &n)| (n, Reverse(v)))
        .collect::<BinaryHeap<_>>();
    let mut tiles = BTreeMap::<usize, [Vec<Edge>; 8]>::new();
    // A vertex supplies one factor, and all incident edges supply its weighted linear cofactor.
    while let Some((n, Reverse(v))) = heap.pop() {
        if n != degrees[v] {
            continue;
        }
        let terms = tiles.entry(v / 8).or_default();
        for &index in &adjacent[v] {
            if !active[index] {
                continue;
            }
            active[index] = false;
            let (a, b, weight) = edges[index];
            terms[v % 8].push(Edge {
                other: if a == v { b } else { a },
                weight,
            });
            for u in [Some(a), (a != b).then_some(b)].into_iter().flatten() {
                degrees[u] -= 1;
                if degrees[u] > 0 {
                    heap.push((degrees[u], Reverse(u)));
                }
            }
        }
    }
    let tiles = tiles
        .into_iter()
        .map(|(pivot, edges)| {
            let degree = edges.iter().map(Vec::len).max().unwrap();
            let terms = (0..degree)
                .map(|i| std::array::from_fn(|k| edges[k].get(i).copied().unwrap_or(ABSENT)))
                .collect();
            Tile { pivot, terms }
        })
        .collect();
    (tiles, cycles)
}

/// The terms introduced by affine constants, with the active mask as a common factor.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    any(target_feature = "gfni", target_feature = "pclmulqdq")
))]
pub fn mask_weights(views: &[Vec<Operand>; 3], weights: &[[u64; 2]], pool: usize) -> Vec<[u64; 2]> {
    let mut out = vec![[0u64; 2]; pool];
    for (j, (a, b)) in views[0].iter().zip(&views[1]).enumerate() {
        for (enabled, source) in [
            (a.constant, b.source),
            (b.constant, a.source),
            (a.constant && b.constant, 0),
        ] {
            if enabled {
                for k in 0..2 {
                    out[source][k] ^= weights[j][k];
                }
            }
        }
    }
    out
}
