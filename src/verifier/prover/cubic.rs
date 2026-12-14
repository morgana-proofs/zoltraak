//! A common quadratic layer over ragged rows. Only materialize the next
//! axis after the previous one has collapsed, so different component widths
//! and call counts do not multiply one another.
mod native;
mod singles;
mod sparse;
#[cfg(test)]
mod tests;
use super::*;
use native::Native;
use singles::Singles;
use sparse::Sparse;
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
impl Weight {
    fn tail(&self, widths: &[usize; 4], axis: usize, mut index: usize) -> F128 {
        let mut v = self.scale;
        for d in axis + 1..4 {
            let len = 1 << widths[d];
            v *= self.axes[d][index & (len - 1)];
            index >>= widths[d];
        }
        v
    }
}

// All profiles keep component rows sparse. Instance folds batch singletons
// or use the four-lane native layout. Gate and low axes use dense rows.
enum Rows {
    Dense(Vec<Row>),
    Packed(Vec<Row>, Singles),
    Native(Native),
    Components(Sparse),
}
pub(super) struct Cubic {
    widths: [usize; 4],
    axis: usize,
    rows: Rows,
    weight: Weight,
    kappa: F128,
}
impl Cubic {
    pub fn new(widths: [usize; 4], mut rows: Vec<Row>, weight: Weight, kappa: F128) -> Self {
        let mut singles = Singles::default();
        singles.gather(&mut rows, widths, &weight);
        Self {
            widths,
            axis: 0,
            rows: Rows::Packed(rows, singles),
            weight,
            kappa,
        }
    }
    pub fn native(widths: [usize; 4], parts: &[Part], weight: Weight) -> Self {
        debug_assert_eq!(widths[3], crate::verifier::rs64::LOW);
        let rows = Native::new(parts, widths[1], widths[2]);
        Self {
            widths,
            axis: 0,
            rows: Rows::Native(rows),
            weight,
            kappa: F128::ONE,
        }
    }
    pub fn message(&self) -> [F128; 4] {
        match &self.rows {
            Rows::Dense(rows) => self.dense_message(rows),
            Rows::Packed(rows, singles) => {
                let extra = singles.message(&self.weight, self.kappa);
                if rows.is_empty() {
                    return extra;
                }
                let msg = self.dense_message(rows);
                std::array::from_fn(|i| msg[i] + extra[i])
            }
            Rows::Native(rows) => rows.message(&self.weight),
            Rows::Components(rows) => rows.message(self),
        }
    }
    fn dense_message(&self, rows: &[Row]) -> [F128; 4] {
        let w = &self.weight;
        parallel::map_reduce_with_state(
            rows.len(),
            || (),
            || [F128::ZERO; 4],
            |(), out, i| {
                let row = &rows[i];
                let v = w.tail(&self.widths, self.axis, row.index);
                if v == F128::ZERO {
                    return;
                }
                let msg = weighted_round_part(&row.values, &w.axes[self.axis], self.kappa);
                for j in 0..4 {
                    out[j] += v * msg[j];
                }
            },
            |a, b| std::array::from_fn(|j| a[j] + b[j]),
        )
    }
    pub fn bind(&mut self, r: F128) {
        poly::fold(&mut self.weight.axes[self.axis], r);
        match &mut self.rows {
            Rows::Dense(rows) => Self::fold_rows(rows, r),
            Rows::Packed(rows, singles) => {
                if !rows.is_empty() {
                    Self::fold_rows(rows, r);
                }
                singles.bind(r);
                singles.gather(rows, self.widths, &self.weight);
            }
            Rows::Native(rows) => rows.bind(r),
            Rows::Components(rows) => rows.bind(r),
        }
    }
    fn fold_rows(rows: &mut [Row], r: F128) {
        parallel::chunks_mut(rows, 16, |_, rows| {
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
    }
    pub fn next(&mut self) {
        self.weight.scale *= self.weight.axes[self.axis][0];
        self.axis += 1;
        if self.axis == 4 {
            return;
        }
        let bits = self.widths[self.axis];
        let old = std::mem::replace(&mut self.rows, Rows::Dense(Vec::new()));
        self.rows = match old {
            Rows::Dense(rows) => Rows::Dense(regroup(entries(rows), bits)),
            Rows::Packed(mut rows, singles) => {
                singles.flush(&mut rows);
                Rows::Components(Sparse::new(entries(rows), self.widths))
            }
            Rows::Native(rows) => Rows::Components(Sparse::new(rows.into_entries(), self.widths)),
            Rows::Components(rows) => Rows::Dense(regroup(rows.into_entries(), bits)),
        };
    }
    pub fn value(&self) -> Abc {
        let Rows::Dense(rows) = &self.rows else {
            unreachable!("terminal value before component reduction")
        };
        rows.first().map_or(EMPTY, |r| r.values[0])
    }
}

fn entries(rows: Vec<Row>) -> impl Iterator<Item = (usize, Abc)> {
    rows.into_iter().map(|r| (r.index, r.values[0]))
}
fn regroup(entries: impl Iterator<Item = (usize, Abc)>, bits: usize) -> Vec<Row> {
    let mut groups = BTreeMap::<usize, Vec<Abc>>::new();
    for (index, abc) in entries {
        let j = index & ((1 << bits) - 1);
        let values = groups.entry(index >> bits).or_default();
        if values.len() <= j {
            values.resize(j + 1, EMPTY);
        }
        values[j] = abc;
    }
    groups
        .into_iter()
        .map(|(index, values)| Row { index, values })
        .collect()
}

/// Sum w(X) (A(X) B(X) + kappa C(X)) over pairs, with zero extension.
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
