//! Sum a projected vector against a product of small weight tables. A block of
//! low coordinates sees only D[l] = sum_h V[l,h] W_high[h]. After its random
//! point is known, contract V in the opposite direction and discard the block.
use super::super::{F128, poly};
use crate::kernels::sumcheck::product_round;
use primitives::multilinear::eq_table_serial;
use std::ops::Range;

pub(super) const BLOCK_BITS: usize = 10;

/// Balance the last two blocks rather than leaving a single high coordinate.
pub(super) fn widths(bits: usize) -> Vec<usize> {
    let mut remaining = bits;
    let mut out = Vec::new();
    while remaining != 0 {
        let width = remaining.div_ceil(remaining.div_ceil(BLOCK_BITS));
        out.push(width);
        remaining -= width;
    }
    out
}

struct Block {
    bits: usize,
    low: Vec<usize>,
    // One end offset per distinct high index, in increasing index order.
    high: Vec<(u128, usize)>,
}
impl Block {
    fn groups(&self) -> impl Iterator<Item = (u128, Range<usize>)> + '_ {
        let mut start = 0;
        self.high.iter().map(move |&(index, end)| {
            let range = start..end;
            start = end;
            (index, range)
        })
    }
    fn contract(&self, values: &[F128], eq: &[F128]) -> Vec<F128> {
        self.groups()
            .map(|(_, range)| {
                self.low[range.clone()]
                    .iter()
                    .zip(&values[range])
                    .fold(primitives::field::F128Unreduced::ZERO, |a, (&i, &v)| {
                        a ^ v.mul_unreduced(eq[i])
                    })
                    .reduce()
            })
            .collect()
    }
}

pub(super) struct Axis {
    blocks: Vec<Block>,
}
impl Axis {
    pub fn new(mut support: Vec<u128>, widths: &[usize]) -> Self {
        let blocks = widths
            .iter()
            .map(|&bits| {
                let mask = (1usize << bits) - 1;
                let low = support.iter().map(|&x| x as usize & mask).collect();
                let mut high = Vec::new();
                let mut end = 0;
                for group in support.chunk_by(|x, y| x >> bits == y >> bits) {
                    end += group.len();
                    high.push((group[0] >> bits, end));
                }
                support = high.iter().map(|&(x, _)| x).collect();
                Block { bits, low, high }
            })
            .collect();
        Self { blocks }
    }
    pub fn widths(&self) -> impl Iterator<Item = usize> + '_ {
        self.blocks.iter().map(|b| b.bits)
    }
    pub fn equality(&self, point: &[F128]) -> Weight {
        let mut rest = point;
        let tables = self
            .widths()
            .map(|bits| eq_table_serial(rest.split_off(..bits).unwrap()))
            .collect();
        debug_assert!(rest.is_empty());
        Weight {
            scale: F128::ONE,
            tables,
        }
    }
    /// Evaluate only on the live matrix indices. The high weight is shared
    /// by the entire group.
    pub fn restrict(&self, weight: &Weight) -> Vec<F128> {
        let block = &self.blocks[0];
        let mut values = Vec::with_capacity(block.low.len());
        for (high, range) in block.groups() {
            let w = weight.suffix(1, high);
            values.extend(block.low[range].iter().map(|&i| w * weight.tables[0][i]));
        }
        values
    }
}

pub(super) struct Weight {
    pub scale: F128,
    pub tables: Vec<Vec<F128>>,
}
impl Weight {
    fn suffix(&self, first: usize, mut index: u128) -> F128 {
        let mut v = self.scale;
        for t in &self.tables[first..] {
            v *= t[index as usize & (t.len() - 1)];
            index >>= t.len().ilog2();
        }
        v
    }
}

pub(super) struct WeightedVector {
    pub values: Vec<F128>,
    pub weights: Vec<Weight>,
}
impl WeightedVector {
    pub fn weight(&self) -> F128 {
        self.weights.iter().map(|w| w.scale).sum()
    }
    pub fn value(&self) -> F128 {
        self.values.first().copied().unwrap_or(F128::ZERO)
    }
}

pub(super) struct Product<'a> {
    pub axis: &'a Axis,
    pub vectors: Vec<WeightedVector>,
    pub point: Vec<F128>,
    block: usize,
    start: usize,
    pairs: Vec<(Vec<F128>, Vec<F128>)>,
}
impl<'a> Product<'a> {
    pub fn new(axis: &'a Axis, vectors: Vec<WeightedVector>) -> Self {
        let mut product = Self {
            axis,
            vectors,
            point: vec![],
            block: 0,
            start: 0,
            pairs: vec![],
        };
        product.prepare();
        product
    }
    pub fn done(&self) -> bool {
        self.block == self.axis.blocks.len()
    }
    fn prepare(&mut self) {
        self.pairs.clear();
        let block = &self.axis.blocks[self.block];
        let n = 1 << block.bits;
        for v in &self.vectors {
            // At the last block all weights multiply the same vector.
            if self.block + 1 == self.axis.blocks.len() {
                let mut a = vec![F128::ZERO; n];
                for (&i, &x) in block.low.iter().zip(&v.values) {
                    a[i] = x;
                }
                let mut b = vec![F128::ZERO; n];
                for w in &v.weights {
                    for (dst, &x) in b.iter_mut().zip(&w.tables[self.block]) {
                        *dst += w.scale * x;
                    }
                }
                self.pairs.push((a, b));
            } else {
                for w in &v.weights {
                    let mut a = vec![F128::ZERO; n];
                    for (high, range) in block.groups() {
                        let h = w.suffix(self.block + 1, high);
                        if h != F128::ZERO {
                            for (&i, &x) in block.low[range.clone()].iter().zip(&v.values[range]) {
                                a[i] += h * x;
                            }
                        }
                    }
                    self.pairs.push((a, w.tables[self.block].clone()));
                }
            }
        }
    }
    pub fn message(&self) -> [F128; 3] {
        let mut out = [F128::ZERO; 3];
        for (a, b) in &self.pairs {
            let m = product_round(a, b);
            out[0] += m[0];
            out[2] += m[2];
        }
        out
    }
    pub fn bind(&mut self, r: F128) {
        self.point.push(r);
        let block = &self.axis.blocks[self.block];
        if self.point.len() - self.start < block.bits {
            for (a, b) in &mut self.pairs {
                poly::fold(a, r);
                poly::fold(b, r);
            }
            return;
        }
        let eq = eq_table_serial(&self.point[self.start..]);
        for v in &mut self.vectors {
            v.values = block.contract(&v.values, &eq);
            for w in &mut v.weights {
                w.scale *= poly::dot(&w.tables[self.block], &eq);
            }
        }
        self.block += 1;
        self.start = self.point.len();
        if !self.done() {
            self.prepare();
        }
    }
}
