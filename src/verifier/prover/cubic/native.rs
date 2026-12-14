//! Keep the native instance stride at 16 while Boolean rows use RS64.
//! Instance bits 4 and 5 select adjacent lanes within each stripe. They
//! remain unbound until normalization, so all transcript rounds are unchanged.
use super::*;

const STRIDE: usize = 16;
const LANES: usize = (1 << crate::verifier::rs64::LOW) / STRIDE;
const PAIR: usize = 2 * LANES;

pub(super) struct Native {
    rows: Vec<Row>,
    z: usize,
    a: usize,
}

impl Native {
    pub(super) fn new(parts: &[Part], z: usize, a: usize) -> Self {
        let mut rows = Vec::new();
        for (c, part) in parts.iter().enumerate() {
            let width = part.channels[..3].iter().map(Vec::len).max().unwrap();
            for j in 0..width {
                for low in 0..part.n.min(STRIDE) {
                    rows.push(Row {
                        index: ((low << a | j) << z) | c,
                        values: Vec::new(),
                    });
                }
            }
        }
        parallel::chunks_mut(&mut rows, 16, |_, chunk| {
            for row in chunk {
                let part = &parts[row.index & ((1 << z) - 1)];
                let j = (row.index >> z) & ((1 << a) - 1);
                let low = row.index >> (z + a);
                let columns = [0, 1, 2].map(|i| part.channels[i].get(j));
                row.values = (low..part.n)
                    .step_by(STRIDE)
                    .map(|y| columns.map(|v| v.map_or(F128::ZERO, |v| v.field(y))))
                    .collect();
            }
        });
        Self { rows, z, a }
    }

    pub(super) fn message(&self, weight: &Weight) -> [F128; 4] {
        let [high, component, gate, low] = &weight.axes;
        parallel::map_reduce_with_state(
            self.rows.len(),
            || (),
            || [F128::ZERO; 4],
            |(), out, i| {
                let row = &self.rows[i];
                let c = row.index & (component.len() - 1);
                let j = (row.index >> self.z) & (gate.len() - 1);
                let l = row.index >> (self.z + self.a);
                let factor = component[c] * gate[j] * weight.scale;
                if factor == F128::ZERO {
                    return;
                }
                let mut msg = [F128::ZERO; 4];
                for (k, group) in row.values.chunks(PAIR).enumerate() {
                    // Sum the quadratic coefficients over the four unbound
                    // lanes before multiplying by the common high weight.
                    let mut p = [F128::ZERO; 3];
                    for lane in 0..group.len().min(LANES) {
                        let w = low[l + STRIDE * lane];
                        let [a, b, c] = group[lane];
                        let ab = a * b;
                        p[0] += w * (ab + c);
                        if let Some(&[x, y, z]) = group.get(lane + LANES) {
                            let quadratic = (a + x) * (b + y);
                            p[1] += w * (x * y + ab + quadratic + c + z);
                            p[2] += w * quadratic;
                        } else {
                            p[1] += w * c;
                            p[2] += w * ab;
                        }
                    }
                    let w0 = high[2 * k];
                    let dw = w0 + high[2 * k + 1];
                    msg[0] += w0 * p[0];
                    msg[1] += w0 * p[1] + dw * p[0];
                    msg[2] += w0 * p[2] + dw * p[1];
                    msg[3] += dw * p[2];
                }
                for d in 0..4 {
                    out[d] += factor * msg[d];
                }
            },
            |a, b| std::array::from_fn(|j| a[j] + b[j]),
        )
    }

    pub(super) fn bind(&mut self, r: F128) {
        parallel::chunks_mut(&mut self.rows, 16, |_, chunk| {
            for row in chunk {
                let n = row.values.len();
                // Each pair of high indices becomes one four-lane group.
                // A final partial group has zeroes in the missing lanes.
                let result = n / PAIR * LANES + (n % PAIR).min(LANES);
                for dst in 0..result {
                    let src = dst + dst / LANES * LANES;
                    let lo = row.values[src];
                    let hi = row.values.get(src + LANES).copied().unwrap_or(EMPTY);
                    row.values[dst] = std::array::from_fn(|i| lo[i] + r * (lo[i] + hi[i]));
                }
                row.values.truncate(result);
            }
        });
    }

    pub(super) fn into_entries(self) -> impl Iterator<Item = (usize, Abc)> {
        let step = STRIDE << (self.z + self.a);
        self.rows.into_iter().flat_map(move |row| {
            debug_assert!(row.values.len() <= LANES);
            row.values
                .into_iter()
                .enumerate()
                .map(move |(lane, value)| (row.index + lane * step, value))
        })
    }
}
