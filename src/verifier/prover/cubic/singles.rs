//! A singleton has only the value at index zero left. Every subsequent
//! bind on the same axis multiplies each of its three entries by 1+r.
use super::*;

#[derive(Default)]
pub(super) struct Singles {
    rows: Vec<Row>,
    // Exclusive end of each batch and the product of 1+r since it joined.
    batches: Vec<(usize, F128)>,
    ab: F128,
    c: F128,
}

impl Singles {
    pub(super) fn gather(&mut self, rows: &mut Vec<Row>, widths: [usize; 4], weight: &Weight) {
        if rows.is_empty() || weight.axes[0].len() <= 1 {
            return;
        }
        let start = self.rows.len();
        if start == 0 {
            self.rows.reserve(rows.len());
        }
        self.rows
            .extend(rows.extract_if(.., |row| row.values.len() == 1));
        let batch = &self.rows[start..];
        if batch.is_empty() {
            return;
        }
        let [ab, c] = parallel::map_reduce_with_state(
            batch.len(),
            || (),
            || [F128::ZERO; 2],
            |(), sum, i| {
                let row = &batch[i];
                let tail = weight.tail(&widths, 0, row.index);
                let [a, b, c] = row.values[0];
                sum[0] += tail * (a * b);
                sum[1] += tail * c;
            },
            |x, y| [x[0] + y[0], x[1] + y[1]],
        );
        self.ab += ab;
        self.c += c;
        self.batches.push((self.rows.len(), F128::ONE));
    }

    pub(super) fn message(&self, weight: &Weight, kappa: F128) -> [F128; 4] {
        if self.rows.is_empty() {
            return [F128::ZERO; 4];
        }
        // (w0 + dw X) (sum_ab (1+X)^2 + kappa sum_c (1+X)).
        let w0 = weight.axes[0][0];
        let dw = w0 + weight.axes[0][1];
        // Only the message uses the RMFE factor. The terminal C claim is unscaled.
        let c = kappa * self.c;
        [
            w0 * (self.ab + c),
            dw * (self.ab + c) + w0 * c,
            w0 * self.ab + dw * c,
            dw * self.ab,
        ]
    }

    pub(super) fn bind(&mut self, r: F128) {
        let factor = F128::ONE + r;
        self.ab *= factor.square();
        self.c *= factor;
        for (_, scale) in &mut self.batches {
            *scale *= factor;
        }
    }

    pub(super) fn flush(mut self, rows: &mut Vec<Row>) {
        if self.rows.is_empty() {
            return;
        }
        let mut start = 0;
        for (end, scale) in self.batches.drain(..) {
            if scale != F128::ONE {
                parallel::chunks_mut(&mut self.rows[start..end], 64, |_, chunk| {
                    for row in chunk {
                        for x in &mut row.values[0] {
                            *x *= scale;
                        }
                    }
                });
            }
            start = end;
        }
        // The row index determines its placement on the next axis.
        if rows.len() < self.rows.len() {
            std::mem::swap(rows, &mut self.rows);
        }
        rows.append(&mut self.rows);
    }
}
