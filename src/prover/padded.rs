//! Constant padding stays implicit. Scratch allocations never change length.

use primitives::field::F128;
use primitives::multilinear::interp;

/// A compact run inside a larger zero-padded truth table.
#[derive(Clone, Copy, Debug)]
pub struct Run {
    pub start: usize,
    pub offset: usize,
    pub len: usize,
}

pub struct PaddedPolynomial {
    pub variables: usize,
    runs: Vec<Run>,
    buffers: [Vec<F128>; 2],
    current: usize,
}

impl PaddedPolynomial {
    pub fn new(variables: usize, pieces: impl IntoIterator<Item = (usize, Vec<F128>)>) -> Self {
        let pieces = pieces.into_iter().collect::<Vec<_>>();
        let capacity =
            pieces.iter().map(|(_, v)| v.len()).sum::<usize>() + pieces.len() * (variables + 2) + 2;
        let mut buffers = [vec![F128::ZERO; capacity], vec![F128::ZERO; capacity]];
        let (mut runs, mut offset) = (Vec::new(), 0);
        let mut end = 0;
        for (start, values) in pieces {
            assert!(start >= end && start + values.len() <= 1usize << variables);
            if values.is_empty() {
                continue;
            }
            buffers[0][offset..offset + values.len()].copy_from_slice(&values);
            end = start + values.len();
            runs.push(Run {
                start,
                offset,
                len: values.len(),
            });
            offset += values.len();
        }
        Self {
            variables,
            runs,
            buffers,
            current: 0,
        }
    }
    pub fn prefix(variables: usize, values: Vec<F128>) -> Self {
        Self::new(variables, [(0, values)])
    }
    pub fn value(&self, index: usize) -> F128 {
        let i = self.runs.partition_point(|r| r.start <= index);
        if i == 0 {
            return F128::ZERO;
        }
        let run = self.runs[i - 1];
        if index < run.start + run.len {
            self.buffers[self.current][run.offset + index - run.start]
        } else {
            F128::ZERO
        }
    }
    pub fn stored(&self) -> usize {
        self.runs.iter().map(|r| r.len).sum()
    }
    pub fn allocation_lengths(&self) -> [usize; 2] {
        self.buffers.each_ref().map(Vec::len)
    }
    /// Disjoint live pair intervals. All pairs outside them have two zero inputs.
    pub fn pairs(&self) -> Vec<std::ops::Range<usize>> {
        let mut ranges: Vec<std::ops::Range<usize>> = Vec::new();
        for run in &self.runs {
            let next = run.start / 2..(run.start + run.len).div_ceil(2);
            match ranges.last_mut() {
                Some(prev) if prev.end >= next.start => prev.end = prev.end.max(next.end),
                _ => ranges.push(next),
            }
        }
        ranges
    }
    pub fn bind(&mut self, r: F128) {
        assert!(self.variables > 0);
        if let [run] = self.runs.as_slice()
            && run.start == 0
        {
            let run = *run;
            let live = run.len.div_ceil(2);
            let [a, b] = &mut self.buffers;
            let (src, dst) = if self.current == 0 { (a, b) } else { (b, a) };
            if !run.len.is_multiple_of(2) {
                src[run.offset + run.len] = F128::ZERO;
            }
            crate::kernels::sumcheck::fold_adjacent(
                &mut dst[..live],
                &src[run.offset..run.offset + 2 * live],
                r,
            );
            self.runs[0] = Run {
                start: 0,
                offset: 0,
                len: live,
            };
            self.current = 1 - self.current;
            self.variables -= 1;
            return;
        }
        let ranges = self.pairs();
        let (mut next, mut offset) = (Vec::with_capacity(ranges.len()), 0);
        for range in ranges {
            let start = range.start;
            for index in range.clone() {
                let v = interp(self.value(2 * index), self.value(2 * index + 1), r);
                self.buffers[1 - self.current][offset + index - start] = v;
            }
            next.push(Run {
                start,
                offset,
                len: range.len(),
            });
            offset += range.len();
        }
        self.runs = next;
        self.current = 1 - self.current;
        self.variables -= 1;
    }
}

/// A zero-padded prefix, used for compact transparent matrix rows.
pub(crate) struct Prefix {
    buffers: [Vec<F128>; 2],
    live: usize,
    current: usize,
}
impl Prefix {
    pub fn new(values: &[F128]) -> Self {
        let mut buffers = [
            vec![F128::ZERO; values.len() + 1],
            vec![F128::ZERO; values.len() + 1],
        ];
        buffers[0][..values.len()].copy_from_slice(values);
        Self {
            buffers,
            live: values.len(),
            current: 0,
        }
    }
    pub fn at(&self, i: usize) -> F128 {
        if i < self.live {
            self.buffers[self.current][i]
        } else {
            F128::ZERO
        }
    }
    pub fn bind(&mut self, r: F128) {
        let live = self.live.div_ceil(2);
        let [a, b] = &mut self.buffers;
        let (src, dst) = if self.current == 0 { (a, b) } else { (b, a) };
        if !self.live.is_multiple_of(2) {
            src[self.live] = F128::ZERO;
        }
        crate::kernels::sumcheck::fold_adjacent(&mut dst[..live], &src[..2 * live], r);
        self.live = live;
        self.current = 1 - self.current;
    }
}
