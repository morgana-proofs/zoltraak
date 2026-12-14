//! A common quadratic layer over ragged rows. Only materialize the next
//! axis after the previous one has collapsed, so different component widths
//! and call counts do not multiply one another.
use super::*;
use std::collections::BTreeMap;
pub(super) type Abc = [F128; 3];
const EMPTY: Abc = [F128::ZERO; 3];
pub(super) struct Row {
    pub index: usize,
    pub values: Vec<Abc>,
}
pub(super) struct Weight {
    pub scale: F128,
    pub axes: [Vec<F128>; 4],
}
pub(super) struct Cubic {
    widths: [usize; 4],
    axis: usize,
    pub rows: Vec<Row>,
    weights: Vec<Weight>,
    kappa: F128,
}
impl Cubic {
    pub fn new(widths: [usize; 4], rows: Vec<Row>, weights: Vec<Weight>, kappa: F128) -> Self {
        Self {
            widths,
            axis: 0,
            rows,
            weights,
            kappa,
        }
    }
    fn tail(&self, w: &Weight, mut index: usize) -> F128 {
        let mut v = w.scale;
        for d in self.axis + 1..4 {
            let len = 1 << self.widths[d];
            v *= w.axes[d][index & (len - 1)];
            index >>= self.widths[d];
        }
        v
    }
    pub fn message(&self) -> [F128; 4] {
        parallel::map_reduce_with_state(
            self.rows.len(),
            Vec::new,
            || [F128::ZERO; 4],
            |buffer: &mut Vec<[F128; 4]>, out, i| {
                let row = &self.rows[i];
                // One weight: its row factor multiplies the finished message.
                if let [w] = &self.weights[..] {
                    let v = self.tail(w, row.index);
                    if v == F128::ZERO {
                        return;
                    }
                    let msg = weighted_round_part(&row.values, &w.axes[self.axis], self.kappa);
                    for j in 0..4 {
                        out[j] += v * msg[j];
                    }
                    return;
                }
                let n = row.values.len().next_multiple_of(2);
                buffer.resize(n, [F128::ZERO; 4]);
                for (j, q) in buffer.iter_mut().enumerate() {
                    *q = [F128::ZERO; 4];
                    q[1..].copy_from_slice(row.values.get(j).unwrap_or(&EMPTY));
                }
                for w in &self.weights {
                    let v = self.tail(w, row.index);
                    if v == F128::ZERO {
                        continue;
                    }
                    for (q, &x) in buffer.iter_mut().zip(&w.axes[self.axis]) {
                        q[0] += v * x;
                    }
                }
                let msg = local_round_part(buffer, self.kappa);
                for j in 0..4 {
                    out[j] += msg[j];
                }
            },
            |a, b| std::array::from_fn(|j| a[j] + b[j]),
        )
    }
    pub fn bind(&mut self, r: F128) {
        parallel::chunks_mut(&mut self.rows, 16, |_, rows| {
            for row in rows {
                let n = row.values.len().div_ceil(2);
                for i in 0..n {
                    let a = row.values[2 * i];
                    let b = row.values.get(2 * i + 1).copied().unwrap_or(EMPTY);
                    row.values[i] = std::array::from_fn(|j| a[j] + r * (a[j] + b[j]));
                }
                row.values.truncate(n);
            }
        });
        for w in &mut self.weights {
            poly::fold(&mut w.axes[self.axis], r);
        }
    }
    pub fn next(&mut self) {
        for w in &mut self.weights {
            w.scale *= w.axes[self.axis][0];
        }
        self.axis += 1;
        if self.axis == 4 {
            return;
        }
        let b = self.widths[self.axis];
        let mut groups = BTreeMap::<usize, Vec<Abc>>::new();
        for row in self.rows.drain(..) {
            let j = row.index & ((1 << b) - 1);
            let values = groups.entry(row.index >> b).or_default();
            if values.len() <= j {
                values.resize(j + 1, EMPTY);
            }
            values[j] = row.values[0];
        }
        self.rows = groups
            .into_iter()
            .map(|(index, values)| Row { index, values })
            .collect();
    }
    pub fn value(&self) -> Abc {
        self.rows.first().map_or(EMPTY, |r| r.values[0])
    }
}

/// [`local_round_part`] on a row and its weights, read in place. Entries
/// past either slice are zero.
fn weighted_round_part(values: &[Abc], weights: &[F128], kappa: F128) -> [F128; 4] {
    let mut h = [F128::ZERO; 4];
    let plain = kappa == F128::ONE;
    let zero = F128::ZERO;
    for j in 0..values.len().min(weights.len()).div_ceil(2) {
        let lo = values[2 * j];
        let hi = values.get(2 * j + 1).copied().unwrap_or(EMPTY);
        let w0 = weights[2 * j];
        let w = (w0, w0 + weights.get(2 * j + 1).copied().unwrap_or(zero));
        let [a, b, c] = std::array::from_fn(|k| (lo[k], lo[k] + hi[k]));
        let c = if plain { c } else { (kappa * c.0, kappa * c.1) };
        let (low, high) = (a.0 * b.0, a.1 * b.1);
        let p = [
            low + c.0,
            (a.0 + a.1) * (b.0 + b.1) + low + high + c.1,
            high,
        ];
        h[0] += w.0 * p[0];
        h[1] += w.0 * p[1] + w.1 * p[0];
        h[2] += w.0 * p[2] + w.1 * p[1];
        h[3] += w.1 * p[2];
    }
    h
}

pub(crate) fn local_round_part(tables: &[[F128; 4]], kappa: F128) -> [F128; 4] {
    let mut h = [F128::ZERO; 4];
    let plain = kappa == F128::ONE;
    for pair in tables.as_chunks::<2>().0 {
        let [w, a, b, c] = std::array::from_fn(|k| (pair[0][k], pair[0][k] + pair[1][k]));
        let c = if plain { c } else { (kappa * c.0, kappa * c.1) };
        // Karatsuba on the linear factors.
        let (low, high) = (a.0 * b.0, a.1 * b.1);
        let p = [
            low + c.0,
            (a.0 + a.1) * (b.0 + b.1) + low + high + c.1,
            high,
        ];
        h[0] += w.0 * p[0];
        h[1] += w.0 * p[1] + w.1 * p[0];
        h[2] += w.0 * p[2] + w.1 * p[1];
        h[3] += w.1 * p[2];
    }
    h
}
