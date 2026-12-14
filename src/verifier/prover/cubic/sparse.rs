//! RS64 component rounds. Keep each row sorted by component so that
//! finding a pair never requires allocating its missing sibling.
use super::*;

#[derive(Clone, Copy)]
struct Cell {
    slot: usize,
    abc: Abc,
}
struct LiveRow {
    index: usize,
    cells: Vec<Cell>,
}

pub(super) struct Sparse(Vec<LiveRow>);

// Compact the row numbering within each low lane, retaining the logical
// coordinate in the output. This avoids a full 2^(row bits + low bits) directory.
struct Directory {
    base: Vec<usize>,
    mask: usize,
    bits: usize,
}
impl Directory {
    fn new(entries: &[(usize, Abc)], [_, z, a, low]: [usize; 4]) -> (Self, usize) {
        let mask = (1 << a) - 1;
        let mut base = vec![0; 1 << low];
        for &(key, _) in entries {
            let outer = key >> z;
            let width = &mut base[outer >> a];
            *width = (*width).max((outer & mask) + 1);
        }
        let mut total = 0;
        for w in &mut base {
            let n = *w;
            *w = total;
            total += n;
        }
        (
            Self {
                base,
                mask,
                bits: a,
            },
            total,
        )
    }
    fn id(&self, key: usize) -> usize {
        self.base[key >> self.bits] + (key & self.mask)
    }
}

impl Sparse {
    pub(super) fn new(entries: impl Iterator<Item = (usize, Abc)>, widths: [usize; 4]) -> Self {
        let mut entries: Vec<_> = entries.filter(|(_, abc)| *abc != EMPTY).collect();
        let (directory, n) = Directory::new(&entries, widths);
        let z = widths[1];
        let mask = (1 << z) - 1;
        // A few high-numbered gates can leave a large gap even within
        // one lane. Bound the directory allocation by the live input.
        if n > entries.len().saturating_mul(8) {
            entries.sort_unstable_by_key(|&(key, _)| key);
            return Self(
                entries
                    .chunk_by(|a, b| a.0 >> z == b.0 >> z)
                    .map(|chunk| LiveRow {
                        index: chunk[0].0 >> z,
                        cells: chunk
                            .iter()
                            .map(|&(key, abc)| Cell {
                                slot: key & mask,
                                abc,
                            })
                            .collect(),
                    })
                    .collect(),
            );
        }
        let mut sizes = vec![0usize; n];
        for &(key, _) in &entries {
            sizes[directory.id(key >> z)] += 1;
        }
        let mut groups = parallel::map_collect(n, |i| LiveRow {
            index: 0,
            cells: Vec::with_capacity(sizes[i]),
        });
        for (key, abc) in entries {
            let row = &mut groups[directory.id(key >> z)];
            row.index = key >> z;
            row.cells.push(Cell {
                slot: key & mask,
                abc,
            });
        }
        groups.retain(|row| !row.cells.is_empty());
        // The batches of singletons can arrive in a different order.
        parallel::chunks_mut(&mut groups, 64, |_, rows| {
            for row in rows {
                row.cells.sort_unstable_by_key(|v| v.slot);
            }
        });
        Self(groups)
    }

    pub(super) fn message(&self, cubic: &Cubic) -> [F128; 4] {
        let w = &cubic.weights[0];
        let axis = &w.axes[1];
        parallel::map_reduce_with_state(
            self.0.len(),
            || (),
            || [F128::ZERO; 4],
            |(), sum, i| {
                let row = &self.0[i];
                let tail = w.tail(&cubic.widths, 1, row.index);
                let mut partial = [F128::ZERO; 4];
                let mut i = 0;
                while i < row.cells.len() {
                    let (slot, pair) = pair(&row.cells, &mut i);
                    let msg = weighted_round_part(&pair, &axis[slot..slot + 2], F128::ONE);
                    for j in 0..4 {
                        partial[j] += msg[j];
                    }
                }
                for j in 0..4 {
                    sum[j] += partial[j] * tail;
                }
            },
            |a, b| std::array::from_fn(|j| a[j] + b[j]),
        )
    }
    pub(super) fn bind(&mut self, r: F128) {
        parallel::chunks_mut(&mut self.0, 32, |_, rows| {
            for row in rows {
                let mut read = 0;
                let mut write = 0;
                while read < row.cells.len() {
                    let (slot, [lo, hi]) = pair(&row.cells, &mut read);
                    let abc = std::array::from_fn(|j| lo[j] + r * (lo[j] + hi[j]));
                    if abc != EMPTY {
                        row.cells[write] = Cell {
                            slot: slot >> 1,
                            abc,
                        };
                        write += 1;
                    }
                }
                row.cells.truncate(write);
            }
        });
    }
    pub(super) fn into_entries(self) -> impl Iterator<Item = (usize, Abc)> {
        self.0.into_iter().filter_map(|row| {
            let cell = row.cells.first()?;
            debug_assert_eq!(cell.slot, 0);
            debug_assert_eq!(row.cells.len(), 1);
            Some((row.index, cell.abc))
        })
    }
}

// Missing left and right siblings have the field value zero. Never store them.
#[inline]
fn pair(cells: &[Cell], read: &mut usize) -> (usize, [Abc; 2]) {
    let Cell { slot, abc } = cells[*read];
    *read += 1;
    if slot & 1 != 0 {
        return (slot - 1, [EMPTY, abc]);
    }
    if *read < cells.len() && cells[*read].slot == slot + 1 {
        *read += 1;
        (slot, [abc, cells[*read - 1].abc])
    } else {
        (slot, [abc, EMPTY])
    }
}
