//! Constant padding stays implicit. Scratch allocations never change length.

use primitives::field::{F64, F128};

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
        let capacity = pieces.iter().map(|(_, v)| v.len()).sum::<usize>() + 1;
        let mut out = Self::allocate(
            variables,
            pieces.iter().map(|(s, v)| (*s, v.len())),
            capacity,
        );
        for (run, (_, values)) in out
            .runs
            .iter()
            .zip(pieces.iter().filter(|(_, v)| !v.is_empty()))
        {
            out.buffers[0][run.offset..run.offset + run.len].copy_from_slice(values);
        }
        out
    }

    /// Read original packed words directly into the single retained field buffer.
    pub(crate) fn from_words<'a>(
        variables: usize,
        pieces: impl IntoIterator<Item = (usize, &'a [F64])>,
    ) -> Self {
        let pieces = pieces.into_iter().collect::<Vec<_>>();
        let capacity = pieces.iter().map(|(_, v)| v.len()).sum::<usize>() + 1;
        let mut out = Self::allocate(
            variables,
            pieces.iter().map(|(s, v)| (*s, v.len())),
            capacity,
        );
        for (run, (_, values)) in out
            .runs
            .iter()
            .zip(pieces.iter().filter(|(_, v)| !v.is_empty()))
        {
            #[cfg(feature = "flock")]
            primitives::field::gf2_64x2::embed_slice(
                values,
                &mut out.buffers[0][run.offset..run.offset + run.len],
            );
            #[cfg(not(feature = "flock"))]
            for (out, &word) in out.buffers[0][run.offset..run.offset + run.len]
                .iter_mut()
                .zip(*values)
            {
                *out = F128::from(word);
            }
        }
        out
    }

    fn allocate(
        variables: usize,
        pieces: impl Iterator<Item = (usize, usize)>,
        capacity: usize,
    ) -> Self {
        // A folded nonempty interval holds at most ceil((len+1)/2)<=len
        // entries; merging intervals cannot increase that sum. One spare slot
        // suffices for the last odd pair, independently of the virtual domain.
        let (mut runs, mut offset) = (Vec::new(), 0);
        let mut end = 0;
        for (start, len) in pieces {
            assert!(start >= end && start + len <= 1usize << variables);
            if len == 0 {
                continue;
            }
            end = start + len;
            runs.push(Run { start, offset, len });
            offset += len;
        }
        Self {
            variables,
            runs,
            buffers: [vec![F128::ZERO; capacity], vec![F128::ZERO; capacity]],
            current: 0,
        }
    }
    pub fn prefix(variables: usize, mut values: Vec<F128>) -> Self {
        let len = values.len();
        assert!(len <= 1usize << variables);
        values.push(F128::ZERO);
        Self {
            variables,
            runs: if len == 0 {
                vec![]
            } else {
                vec![Run {
                    start: 0,
                    offset: 0,
                    len,
                }]
            },
            buffers: [values, vec![F128::ZERO; len + 1]],
            current: 0,
        }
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
    /// Fill a contiguous interval with live values and implicit zeros.
    pub fn fill(&self, start: usize, out: &mut [F128]) {
        fill_runs(&self.runs, &self.buffers[self.current], start, out);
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
            parallel::chunks_mut(&mut dst[..live], 128, |task, out| {
                let start = run.offset + 256 * task;
                crate::kernels::sumcheck::fold_adjacent(out, &src[start..start + 2 * out.len()], r);
            });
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
        let mut tasks = Vec::new();
        for range in ranges {
            let start = range.start;
            for index in (range.start..range.end).step_by(128) {
                let n = (range.end - index).min(128);
                tasks.push((index, offset + index - start, n));
            }
            next.push(Run {
                start,
                offset,
                len: range.len(),
            });
            offset += range.len();
        }
        let [a, b] = &mut self.buffers;
        let (src, dst) = if self.current == 0 { (a, b) } else { (b, a) };
        let ptr = parallel::SendPtr(dst.as_mut_ptr());
        parallel::map_reduce_with_state(
            tasks.len(),
            || Box::new([F128::ZERO; 256]),
            || (),
            |values, (), task| {
                let (index, offset, n) = tasks[task];
                fill_runs(&self.runs, src, 2 * index, &mut values[..2 * n]);
                // SAFETY: the pair intervals are disjoint, their compact output
                // offsets are prefix sums, and each task owns its one window.
                let out = unsafe { ptr.slice(offset, n) };
                crate::kernels::sumcheck::fold_adjacent(out, &values[..2 * n], r);
            },
            |(), ()| (),
        );
        self.runs = next;
        self.current = 1 - self.current;
        self.variables -= 1;
    }
}

fn fill_runs(runs: &[Run], values: &[F128], start: usize, out: &mut [F128]) {
    out.fill(F128::ZERO);
    let end = start + out.len();
    let first = runs.partition_point(|r| r.start + r.len <= start);
    for run in &runs[first..] {
        if run.start >= end {
            break;
        }
        let lo = start.max(run.start);
        let hi = end.min(run.start + run.len);
        out[lo - start..hi - start]
            .copy_from_slice(&values[run.offset + lo - run.start..run.offset + hi - run.start]);
    }
}

/// A zero-padded prefix, used for compact transparent matrix rows.
pub(crate) struct Prefix {
    buffers: [Vec<F128>; 2],
    live: usize,
    current: usize,
}
impl Prefix {
    pub fn from_vec(mut values: Vec<F128>) -> Self {
        let live = values.len();
        values.push(F128::ZERO);
        Self {
            buffers: [values, vec![F128::ZERO; live + 1]],
            live,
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
    pub fn len(&self) -> usize {
        self.live
    }
    pub fn fill(&self, start: usize, out: &mut [F128]) {
        out.fill(F128::ZERO);
        let n = self.live.saturating_sub(start).min(out.len());
        if n != 0 {
            out[..n].copy_from_slice(&self.buffers[self.current][start..start + n]);
        }
    }
    pub fn bind(&mut self, r: F128) {
        let live = self.live.div_ceil(2);
        let [a, b] = &mut self.buffers;
        let (src, dst) = if self.current == 0 { (a, b) } else { (b, a) };
        if !self.live.is_multiple_of(2) {
            src[self.live] = F128::ZERO;
        }
        parallel::chunks_mut(&mut dst[..live], 128, |task, out| {
            let start = 256 * task;
            crate::kernels::sumcheck::fold_adjacent(out, &src[start..start + 2 * out.len()], r);
        });
        self.live = live;
        self.current = 1 - self.current;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::multilinear::interp;

    #[test]
    fn one_spare_slot_suffices_for_odd_starts_singletons_and_merging_runs() {
        for singleton in [false, true] {
            let pieces = (0..49)
                .map(|i| {
                    let start = 8 * i + i % 2;
                    let len = if singleton { 1 } else { 1 + i % 5 };
                    (
                        start,
                        (0..len)
                            .map(|j| F128::new((start + j + 3) as u64, (7 * j + 9) as u64))
                            .collect::<Vec<_>>(),
                    )
                })
                .collect::<Vec<_>>();
            let live = pieces.iter().map(|(_, v)| v.len()).sum::<usize>();
            let mut dense = vec![F128::ZERO; 512];
            for (start, values) in &pieces {
                dense[*start..*start + values.len()].copy_from_slice(values);
            }
            let mut sparse = PaddedPolynomial::new(9, pieces);
            assert_eq!(sparse.allocation_lengths(), [live + 1; 2]);
            for step in 0..=9 {
                let mut got = vec![F128::ZERO; dense.len()];
                sparse.fill(0, &mut got);
                assert_eq!(got, dense);
                assert!(sparse.stored() <= live);
                assert_eq!(sparse.allocation_lengths(), [live + 1; 2]);
                if step == 9 {
                    break;
                }
                let r = [F128::ZERO, F128::ONE, F128::new(37, 41)][step % 3];
                sparse.bind(r);
                dense = dense
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|v| interp(v[0], v[1], r))
                    .collect();
            }
        }
    }

    #[test]
    fn word_runs_and_owned_prefixes_preserve_values_without_a_staging_copy() {
        let words = (0..65)
            .map(|i| F64((13 * i + 7) as u64))
            .collect::<Vec<_>>();
        let mut sparse = PaddedPolynomial::from_words(8, [(1, &words[..3]), (64, &words[3..])]);
        assert_eq!(sparse.allocation_lengths(), [66; 2]);
        let mut dense = vec![F128::ZERO; 256];
        dense[1..4]
            .iter_mut()
            .zip(&words[..3])
            .for_each(|(o, &v)| *o = F128::from(v));
        dense[64..126]
            .iter_mut()
            .zip(&words[3..])
            .for_each(|(o, &v)| *o = F128::from(v));
        for step in 0..=8 {
            let mut got = vec![F128::ZERO; dense.len()];
            sparse.fill(0, &mut got);
            assert_eq!(got, dense);
            if step == 8 {
                break;
            }
            let r = F128::new((step + 3) as u64, 17);
            sparse.bind(r);
            dense = dense
                .as_chunks::<2>()
                .0
                .iter()
                .map(|v| interp(v[0], v[1], r))
                .collect();
        }
        let mut values = Vec::with_capacity(66);
        values.extend(words.iter().copied().map(F128::from));
        let ptr = values.as_ptr();
        let owned = PaddedPolynomial::prefix(8, values);
        assert_eq!(owned.buffers[0].as_ptr(), ptr);
        let mut values = Vec::with_capacity(66);
        values.extend(words.into_iter().map(F128::from));
        let ptr = values.as_ptr();
        let prefix = Prefix::from_vec(values);
        assert_eq!(prefix.buffers[0].as_ptr(), ptr);
    }

    #[test]
    fn sparse_run_windows_match_dense_folds_without_resizing() {
        let pieces = [(1, 3), (4, 7), (63, 3), (127, 1), (250, 5)].map(|(start, n)| {
            (
                start,
                (0..n)
                    .map(|i| F128::new((start + i + 3) as u64, (7 * i + 5) as u64))
                    .collect::<Vec<_>>(),
            )
        });
        let mut dense = vec![F128::ZERO; 256];
        for (start, values) in &pieces {
            dense[*start..*start + values.len()].copy_from_slice(values);
        }
        let mut sparse = PaddedPolynomial::new(8, pieces);
        let allocations = sparse.allocation_lengths();
        for round in 0..=8 {
            for start in (0..dense.len()).step_by(7) {
                let n = (dense.len() - start).min(19);
                let mut actual = vec![F128::ONE; n];
                sparse.fill(start, &mut actual);
                assert_eq!(actual, dense[start..start + n]);
            }
            assert_eq!(sparse.allocation_lengths(), allocations);
            if round == 8 {
                break;
            }
            let r = match round % 3 {
                0 => F128::ZERO,
                1 => F128::ONE,
                _ => F128::new(31, 37),
            };
            sparse.bind(r);
            dense = dense
                .as_chunks::<2>()
                .0
                .iter()
                .map(|p| interp(p[0], p[1], r))
                .collect();
        }
    }
}
