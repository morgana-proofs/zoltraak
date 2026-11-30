//! A shared XOR straight-line program for public affine maps.
//! The same graph evaluates bit-sliced witnesses and transposes field-valued claims.

use super::xor8;
use crate::description::AffineBit;
use primitives::field::F128;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};
use std::sync::Arc;

type Pair = (usize, usize);
type Shape = (usize, Vec<Vec<usize>>);
pub(super) type PlanCache = HashMap<Shape, Arc<LinearPlan>>;

pub(super) trait Bits: Copy {
    fn zero() -> Self;
    fn xor(self, other: Self) -> Self;
}
impl Bits for u16 {
    fn zero() -> Self {
        0
    }
    fn xor(self, other: Self) -> Self {
        self ^ other
    }
}
impl Bits for [u64; 8] {
    fn zero() -> Self {
        [0; 8]
    }
    fn xor(self, other: Self) -> Self {
        xor8(self, other)
    }
}

pub(super) struct LinearPlan {
    inputs: usize,
    nodes: Vec<Vec<usize>>,
    outputs: Vec<usize>,
}

fn pairs(row: &[usize]) -> impl Iterator<Item = Pair> + '_ {
    row.iter()
        .enumerate()
        .flat_map(|(i, &a)| row[i + 1..].iter().map(move |&b| (a, b)))
}

impl LinearPlan {
    fn compile(inputs: usize, terms: &[Vec<usize>]) -> Self {
        let mut unique = HashMap::new();
        let mut rows = Vec::new();
        let output_rows = terms
            .iter()
            .map(|row| {
                *unique.entry(row.clone()).or_insert_with(|| {
                    let i = rows.len();
                    rows.push(row.clone());
                    i
                })
            })
            .collect::<Vec<_>>();
        let mut uses = vec![Vec::new(); inputs + 1];
        let mut counts = HashMap::<Pair, usize>::new();
        for (r, row) in rows.iter().enumerate() {
            // Keep pair discovery bounded; dense rows still compile in linear space.
            if row.len() > 32 {
                continue;
            }
            for &a in row {
                uses[a].push(r);
            }
            for pair in pairs(row) {
                *counts.entry(pair).or_default() += 1;
            }
        }
        let mut heap = counts
            .iter()
            .filter(|&(_, &n)| n > 1)
            .map(|(&p, &n)| (n, Reverse(p)))
            .collect::<BinaryHeap<_>>();
        let mut nodes = Vec::new();
        // Replace a repeated pair in every row using it. Heap entries are lazy; only the current
        // count can select a pair. The tie break is deterministic, independent of HashMap order.
        while let Some((n, Reverse((a, b)))) = heap.pop() {
            if counts.get(&(a, b)).copied() != Some(n) {
                continue;
            }
            let id = inputs + 1 + nodes.len();
            let affected = uses[a]
                .iter()
                .copied()
                .filter(|&r| rows[r].binary_search(&a).is_ok() && rows[r].binary_search(&b).is_ok())
                .collect::<Vec<_>>();
            debug_assert_eq!(affected.len(), n);
            nodes.push((a, b));
            let mut changes = HashMap::<Pair, isize>::new();
            for &r in &affected {
                let row = &mut rows[r];
                for p in pairs(row) {
                    *changes.entry(p).or_default() -= 1;
                }
                row.retain(|&v| v != a && v != b);
                row.push(id);
                for p in pairs(row) {
                    *changes.entry(p).or_default() += 1;
                }
            }
            uses.push(affected);
            for (p, delta) in changes {
                if delta == 0 {
                    continue;
                }
                let count = counts.entry(p).or_default();
                *count = count.checked_add_signed(delta).unwrap();
                if *count > 1 {
                    heap.push((*count, Reverse(p)));
                }
            }
        }
        let mut intern = nodes
            .iter()
            .copied()
            .enumerate()
            .map(|(i, p)| (p, inputs + 1 + i))
            .collect::<HashMap<_, _>>();
        let outputs = rows
            .iter()
            .map(|row| {
                let mut iter = row.iter().copied();
                let Some(mut a) = iter.next() else {
                    return inputs;
                };
                for b in iter {
                    let p = (a.min(b), a.max(b));
                    a = *intern.entry(p).or_insert_with(|| {
                        let id = inputs + 1 + nodes.len();
                        nodes.push(p);
                        id
                    });
                }
                a
            })
            .collect::<Vec<_>>();
        let outputs = output_rows
            .into_iter()
            .map(|r| outputs[r])
            .collect::<Vec<_>>();
        let mut references = vec![0usize; inputs + 1 + nodes.len()];
        let mut is_output = vec![false; references.len()];
        for &(a, b) in &nodes {
            references[a] += 1;
            references[b] += 1;
        }
        for &out in &outputs {
            is_output[out] = true;
        }
        let mut remap = (0..references.len()).collect::<Vec<_>>();
        let mut compact = Vec::new();
        // Flock-style n-ary XOR rows: a private single-use intermediate stays in its
        // consumer's accumulator, instead of making another full bit-sliced memory row.
        for (i, &(a, b)) in nodes.iter().enumerate() {
            let id = inputs + 1 + i;
            if references[id] <= 1 && !is_output[id] {
                continue;
            }
            let mut pending = vec![b, a];
            let mut terms = Vec::new();
            while let Some(v) = pending.pop() {
                if v > inputs && references[v] == 1 && !is_output[v] {
                    let (a, b) = nodes[v - inputs - 1];
                    pending.extend([b, a]);
                } else {
                    terms.push(remap[v]);
                }
            }
            remap[id] = inputs + 1 + compact.len();
            compact.push(terms);
        }
        Self {
            inputs,
            nodes: compact,
            outputs: outputs.into_iter().map(|v| remap[v]).collect(),
        }
    }
    fn workspace(&self) -> usize {
        self.inputs + 1 + self.nodes.len()
    }
}

pub(super) struct AffinePlan {
    linear: Arc<LinearPlan>,
    constants: Vec<bool>,
}

impl AffinePlan {
    pub fn new(inputs: usize, matrices: &[&[AffineBit]], cache: &mut PlanCache) -> Self {
        let rows = matrices
            .iter()
            .flat_map(|rows| rows.iter())
            .collect::<Vec<_>>();
        let terms = rows
            .iter()
            .map(|row| {
                let mut terms = row.terms.iter().map(|&j| j as usize).collect::<Vec<_>>();
                terms.sort_unstable();
                let mut out = Vec::new();
                for term in terms {
                    if out.last() == Some(&term) {
                        out.pop();
                    } else {
                        out.push(term);
                    }
                }
                out
            })
            .collect::<Vec<_>>();
        let key = (inputs, terms);
        let linear = cache
            .entry(key.clone())
            .or_insert_with(|| Arc::new(LinearPlan::compile(inputs, &key.1)))
            .clone();
        Self {
            linear,
            constants: rows.into_iter().map(|r| r.constant).collect(),
        }
    }
    pub fn workspace(&self) -> usize {
        self.linear.workspace()
    }
    pub fn outputs(&self) -> usize {
        self.constants.len()
    }
    pub fn xor_count(&self) -> usize {
        self.linear
            .nodes
            .iter()
            .map(|row| row.len().saturating_sub(1))
            .sum()
    }
    pub fn operand_layout(&self) -> super::operands::OperandLayout {
        super::operands::OperandLayout::new(
            &self.linear.outputs,
            &self.constants,
            self.linear.inputs,
        )
    }
    pub fn node<T: Bits>(&self, workspace: &[T], node: usize) -> T {
        workspace[node]
    }
    pub fn evaluate<T: Bits>(&self, workspace: &mut [T]) {
        let plan = &self.linear;
        workspace[plan.inputs] = T::zero();
        for (i, terms) in plan.nodes.iter().enumerate() {
            let mut value = workspace[terms[0]];
            for &v in &terms[1..] {
                value = value.xor(workspace[v]);
            }
            workspace[plan.inputs + 1 + i] = value;
        }
    }
    #[inline(always)]
    pub fn output<T: Bits>(&self, workspace: &[T], r: usize, mask: T) -> T {
        let value = workspace[self.linear.outputs[r]];
        if self.constants[r] {
            value.xor(mask)
        } else {
            value
        }
    }
    pub fn pullback(&self, weights: &[F128], scale: [F128; 3]) -> (Vec<F128>, F128) {
        let width = self.constants.len() / 3;
        let mut values = vec![F128::ZERO; self.workspace()];
        let mut constant = F128::ZERO;
        for (side, scale) in scale.into_iter().enumerate() {
            for (r, &weight) in weights[..width].iter().enumerate() {
                let weight = scale * weight;
                let r = side * width + r;
                values[self.linear.outputs[r]] += weight;
                if self.constants[r] {
                    constant += weight;
                }
            }
        }
        for (i, terms) in self.linear.nodes.iter().enumerate().rev() {
            let weight = values[self.linear.inputs + 1 + i];
            for &v in terms {
                values[v] += weight;
            }
        }
        values.truncate(self.linear.inputs);
        (values, constant)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_xors_and_reverse_weights_match_expanded_affine_maps() {
        let matrices: [Vec<AffineBit>; 3] = std::array::from_fn(|side| {
            (0..73)
                .map(|r| {
                    let mut terms = vec![0, 3, 5, 9, (r % 13) as u32, ((r + side) % 13) as u32];
                    if r % 3 == 0 {
                        terms.extend([8, 8]);
                    }
                    if r % 4 == 0 {
                        terms.extend(13..97);
                    }
                    AffineBit {
                        terms,
                        constant: (r + side) % 5 == 0,
                    }
                })
                .collect()
        });
        let plan = AffinePlan::new(
            97,
            &matrices.each_ref().map(|m| &m[..]),
            &mut PlanCache::new(),
        );
        let mut workspace = vec![[0u64; 8]; plan.workspace()];
        for (i, row) in workspace[..97].iter_mut().enumerate() {
            *row = std::array::from_fn(|j| {
                (i as u64 + 17).wrapping_mul(0xd1342543de82ef95u64.rotate_left(j as u32))
            });
        }
        let mask = [u64::MAX, u64::MAX, 0xf, 0, 0, 0, 0, 0];
        for row in &mut workspace[..97] {
            for (x, m) in row.iter_mut().zip(mask) {
                *x &= m;
            }
        }
        plan.evaluate(&mut workspace);
        for (r, row) in matrices.iter().flatten().enumerate() {
            let mut want = if row.constant { mask } else { [0; 8] };
            for &j in &row.terms {
                want = xor8(want, workspace[j as usize]);
            }
            assert_eq!(plan.output(&workspace, r, mask), want);
        }
        let weights = (0..73)
            .map(|i| F128::new(i + 99, 3 * i + 17))
            .collect::<Vec<_>>();
        let scale = [F128::ONE, F128::new(13, 29), F128::new(301, 12)];
        let (got, affine) = plan.pullback(&weights, scale);
        let mut want = vec![F128::ZERO; 97];
        let mut constant = F128::ZERO;
        for (matrix, scale) in matrices.iter().zip(scale) {
            for (row, &w) in matrix.iter().zip(&weights) {
                for &j in &row.terms {
                    want[j as usize] += scale * w;
                }
                if row.constant {
                    constant += scale * w;
                }
            }
        }
        assert_eq!((got, affine), (want, constant));
        assert!(plan.xor_count() < matrices.iter().flatten().map(|r| r.terms.len()).sum());
    }
}
