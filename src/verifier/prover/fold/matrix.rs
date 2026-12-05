//! Prepared matrix-vector products on the live row and column coordinates.
use super::super::{F64, F128, Program, Verifier, native};
use super::axis::{self, Axis, BLOCK_BITS};
use crate::verifier::{keccak::BITS, round_matrix::WIRE_BITS};
use std::{collections::HashMap, sync::OnceLock};

struct SparseRows {
    offsets: Vec<usize>,
    terms: Vec<(usize, F128)>,
}
impl SparseRows {
    fn new(n: usize, entries: impl Iterator<Item = (usize, usize, F128)> + Clone) -> Self {
        let mut offsets = vec![0; n + 1];
        for (row, _, _) in entries.clone() {
            offsets[row + 1] += 1;
        }
        for i in 0..n {
            offsets[i + 1] += offsets[i];
        }
        let mut next = offsets[..n].to_vec();
        let mut terms = vec![(0, F128::ZERO); offsets[n]];
        for (row, col, w) in entries {
            terms[next[row]] = (col, w);
            next[row] += 1;
        }
        Self { offsets, terms }
    }
    fn apply(&self, input: &[F128]) -> Vec<F128> {
        let mut out = vec![F128::ZERO; self.offsets.len() - 1];
        parallel::chunks_mut(&mut out, 512, |chunk, rows| {
            for (dst, bounds) in rows.iter_mut().zip(self.offsets[chunk * 512..].windows(2)) {
                let mut sum = F128::ZERO;
                for &(col, coefficient) in &self.terms[bounds[0]..bounds[1]] {
                    let x = input[col];
                    sum += if coefficient == F128::ONE {
                        x
                    } else if coefficient.c1 == 0 {
                        x.mul_base(F64(coefficient.c0))
                    } else {
                        x * coefficient
                    };
                }
                *dst = sum;
            }
        });
        out
    }
}

pub(in crate::verifier) struct FoldMatrices {
    forward: SparseRows,
    transpose: SparseRows,
    row_indices: Vec<u128>,
    rows: OnceLock<Axis>,
    wide_word_rows: OnceLock<Axis>,
    columns: Axis,
    pub(super) wires: Axis,
}
impl FoldMatrices {
    pub(super) fn new(key: &Verifier) -> Self {
        let p = key.program();
        let source_bits = 1 + usize::from(p.input_bits);
        let raw = key
            .entries()
            .filter(|e| e.value() != crate::transcript::ZERO)
            .map(|e| {
                let row = (u128::from(e.row) << 3) | e.channel as u128;
                let u = e.column.map_or(1, |x| 2 * u128::from(x));
                let col = (u128::from(e.component) << source_bits) | u;
                (row, col, native(e.value()))
            })
            .collect::<Vec<_>>();
        let support = |mut keys: Vec<u128>| {
            keys.sort_unstable();
            keys.dedup();
            let indices: HashMap<_, _> = keys.iter().copied().zip(0..).collect();
            (keys, indices)
        };
        let (row_indices, rows) = support(raw.iter().map(|e| e.0).collect());
        let (col_indices, cols) = support(raw.iter().map(|e| e.1).collect());
        let entries = raw
            .into_iter()
            .map(|(r, c, w)| (rows[&r], cols[&c], w))
            .collect::<Vec<_>>();
        let forward = SparseRows::new(rows.len(), entries.iter().copied());
        let transpose = SparseRows::new(cols.len(), entries.iter().map(|&(r, c, w)| (c, r, w)));
        Self {
            forward,
            transpose,
            row_indices,
            rows: OnceLock::new(),
            wide_word_rows: OnceLock::new(),
            columns: Axis::new(col_indices, &axis::widths(source_bits + p.z())),
            wires: Axis::new((0..BITS as u128).collect(), &[6, WIRE_BITS - 6]),
        }
    }
    pub(super) fn tensor(&self, p: &Program, fresh: bool) -> Matrix<'_> {
        let a = usize::from(p.output_bits);
        // Independent gamma coefficients form one arbitrary dense table. Keep
        // its word bits together. Point-only folds can always use small blocks.
        let wide = fresh && p.words() > BLOCK_BITS;
        let cache = if wide {
            &self.wide_word_rows
        } else {
            &self.rows
        };
        let rows = cache.get_or_init(|| {
            let first = axis::widths(a)[0].max(if wide {
                p.words()
            } else {
                p.words().min(BLOCK_BITS)
            });
            let mut widths = vec![3, first];
            widths.extend(axis::widths(a - first));
            Axis::new(self.row_indices.clone(), &widths)
        });
        Matrix::Tensor(self, rows)
    }
}

#[derive(Clone, Copy)]
pub(super) enum Matrix<'a> {
    Tensor(&'a FoldMatrices, &'a Axis),
    Keccak(&'a Axis),
}
impl<'a> Matrix<'a> {
    pub fn rows(self) -> &'a Axis {
        match self {
            Self::Tensor(_, r) | Self::Keccak(r) => r,
        }
    }
    pub fn columns(self) -> &'a Axis {
        match self {
            Self::Tensor(m, _) => &m.columns,
            Self::Keccak(a) => a,
        }
    }
    pub fn apply(self, v: &[F128]) -> Vec<F128> {
        match self {
            Self::Tensor(m, _) => m.forward.apply(v),
            Self::Keccak(_) => {
                let mut out = vec![F128::ZERO; BITS];
                keccak256::positions::linear(v, &mut out, |a, b| a + b);
                out
            }
        }
    }
    pub fn transpose(self, v: &[F128]) -> Vec<F128> {
        match self {
            Self::Tensor(m, _) => m.transpose.apply(v),
            Self::Keccak(_) => leanvm_verifier::keccak::linear_transpose(v),
        }
    }
}
