//! Wire tiles around the donor row-map, fold-row and fused quad kernels.
//! Rows are published before gate jobs read their possibly nonlocal operand views.

use super::super::operands::Run;
use super::*;
use std::ops::Range;

// Two AVX-512 byte-map registers; all row boundaries retain SIMD/cache-line alignment.
pub(super) const WIRES: usize = 128;

pub(super) struct GateTile {
    weights: Vec<u64>,
    constant: Vec<u64>,
    runs: Vec<Run>,
    linear: Vec<(usize, Element)>,
}

impl Round {
    pub(super) fn tile_rows(&self, rows: Rows, dispatch: Dispatch) -> bool {
        let jobs = rows.segments * rows.live.div_ceil(rows.m.min(4));
        jobs != 0 && dispatch.workers() > jobs && self.bits >= 2 * WIRES && self.layout.gates != 0
    }

    fn gate_tiles(&self) -> &[GateTile] {
        self.tiles.get_or_init(|| {
            let width = self.layout.gates;
            let count = width.div_ceil(WIRES);
            let planes = |source: &[u64], range: Range<usize>| {
                let mut out = Vec::with_capacity(source.len() / width * range.len());
                for plane in source.chunks_exact(width) {
                    out.extend_from_slice(&plane[range.clone()]);
                }
                out
            };
            (0..count)
                .map(|tile| {
                    let range = tile * WIRES..((tile + 1) * WIRES).min(width);
                    let mut runs = Vec::new();
                    let mut start = 0;
                    for &(len, sources, constants) in &self.layout.runs {
                        let a = range.start.max(start);
                        let b = range.end.min(start + len);
                        if a < b {
                            runs.push((b - a, sources.map(|s| s + a - start), constants));
                        }
                        start += len;
                    }
                    GateTile {
                        weights: planes(&self.weights, range.clone()),
                        constant: planes(&self.constant, range),
                        runs,
                        linear: self.linear[self.linear.len() * tile / count
                            ..self.linear.len() * (tile + 1) / count]
                            .to_vec(),
                    }
                })
                .collect()
        })
    }

    fn tile_terms(&self, tile: &GateTile, rows: [&[u64]; 4]) -> [[u64; 4]; 8] {
        self.field.__quad_sums_views(
            &tile.weights,
            &tile.constant,
            rows,
            self.bits,
            tile.constant.len() / 2,
            &tile.runs,
            &tile.linear,
        )
    }

    pub(super) fn row_sums(&self, rows: [&[u64]; 4], dispatch: Dispatch) -> [[u64; 4]; 8] {
        if !self.tile_rows(
            Rows {
                m: 1,
                live: 1,
                segments: 1,
            },
            dispatch,
        ) {
            return self.field.__quad_sums_views(
                &self.weights,
                &self.constant,
                rows,
                self.bits,
                self.layout.gates,
                &self.layout.runs,
                &self.linear,
            );
        }
        let tiles = self.gate_tiles();
        dispatch.reduce(
            tiles.len(),
            || (),
            || [[0; 4]; 8],
            |(), sum, i| {
                let terms = self.tile_terms(&tiles[i], rows);
                for (out, term) in sum.iter_mut().flatten().zip(terms.iter().flatten()) {
                    *out ^= term;
                }
            },
            |mut a, b| {
                for (a, b) in a.iter_mut().flatten().zip(b.iter().flatten()) {
                    *a ^= b;
                }
                a
            },
        )
    }

    #[allow(clippy::too_many_arguments)] // Same row layout and dispatcher as the donor pass, plus tile width.
    fn fill_tiles(
        &self,
        to: Rows,
        dst: &mut [MaybeUninit<u64>],
        dispatch: Dispatch,
        rows_per_job: usize,
        write: impl Fn(&mut [u64], &mut [u64], usize, usize, Range<usize>) + Sync,
    ) {
        let columns = self.bits.div_ceil(WIRES);
        let groups = to.live.div_ceil(rows_per_job);
        let ptr = parallel::SendPtr(dst[..to.len() * self.row_words()].as_mut_ptr());
        dispatch.reduce(
            to.segments * groups * columns,
            || (vec![0; 8 * WIRES], vec![0; 4 * WIRES]),
            || (),
            |(input, output), (), task| {
                let column = task % columns;
                let group = task / columns;
                let (segment, r) = (group / groups, rows_per_job * (group % groups));
                let range = column * WIRES..((column + 1) * WIRES).min(self.bits);
                let width = range.len();
                let rows = (to.live - r).min(rows_per_job);
                let output = &mut output[..rows * 2 * width];
                write(input, output, segment, r, range.clone());
                for row in 0..rows {
                    for limb in 0..2 {
                        let start = (to.live * segment + r + row) * self.row_words()
                            + limb * self.bits
                            + range.start;
                        // SAFETY: jobs partition rows and wire ranges. Each limb window is
                        // disjoint and in the fixed destination extent. The dispatch joins
                        // every write before any gate task reads a completed row.
                        // Use the standard cached copy: gate jobs read this table
                        // immediately after the join, unlike the fused streaming pass.
                        unsafe {
                            std::ptr::copy_nonoverlapping(
                                output.as_ptr().add((2 * row + limb) * width),
                                ptr.add(start).cast::<u64>(),
                                width,
                            );
                        }
                    }
                }
            },
            |(), ()| (),
        );
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn pass_tiled(
        &self,
        to: Rows,
        dst: &mut [MaybeUninit<u64>],
        pads: &[u64],
        point: &[F128],
        dispatch: Dispatch,
        rows_per_job: usize,
        write: impl Fn(&mut [u64], &mut [u64], usize, usize, Range<usize>) + Sync,
    ) -> ((F128, F128), Option<Quad>) {
        self.fill_tiles(to, dst, dispatch, rows_per_job, write);
        let group = to.m.min(4);
        let next = point.first().copied();
        let tasks = to.live.div_ceil(group);
        let point = if group == 4 { &point[1..] } else { point };
        let (local, segment) = point.split_at((to.m / group).ilog2() as usize);
        let eq = eq_prefix(local, tasks);
        let segments = eq_prefix(segment, to.segments);
        let tiles = self.gate_tiles();
        let sums = dispatch.reduce(
            to.segments * tasks * tiles.len(),
            || (),
            Sums::default,
            |(), sums, task| {
                let tile = &tiles[task % tiles.len()];
                let task = task / tiles.len();
                let (segment, t) = (task / tasks, task % tasks);
                let rows = std::array::from_fn(|k| {
                    // SAFETY: the joined fill initialized all live rows. Other rows are
                    // read from the segment's initialized padding, as in Round::pass.
                    unsafe { to.row(dst, pads, segment, group * t + k % group, self.row_words()) }
                });
                let terms = self.tile_terms(tile, rows);
                let weight = self.field.to_poly(eq[t] * segments[segment]);
                for (out, term) in sums.0.iter_mut().zip(&terms) {
                    add_mul(out, term, &weight);
                }
            },
            Sums::merge,
        );
        self.finish_sums(sums, group, next)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn fold_tiled(
        &self,
        src: &[MaybeUninit<u64>],
        from: Rows,
        dst: &mut [MaybeUninit<u64>],
        pads: &[u64],
        challenges: &[F128],
        point: &[F128],
        dispatch: Dispatch,
    ) -> (TailMessage, Option<SingleRow>) {
        let to = challenges.iter().fold(from, |layout, _| layout.next());
        let eq = eq_table(challenges)
            .iter()
            .map(|&e| self.field.to_poly(e))
            .collect::<Vec<_>>();
        let write = |input: &mut [u64], out: &mut [u64], segment, r, range: Range<usize>| {
            let width = range.len();
            let v = to.m * segment + r;
            for b in 0..eq.len() {
                let u = eq.len() * v + b;
                // SAFETY: the previous pass initialized the live source prefix; this
                // is the same row selection, including padding, as Round::fold.
                let row = unsafe { from.row(src, pads, u / from.m, u % from.m, self.row_words()) };
                for limb in 0..2 {
                    input[(2 * b + limb) * width..(2 * b + limb + 1) * width].copy_from_slice(
                        &row[limb * self.bits + range.start..limb * self.bits + range.end],
                    );
                }
            }
            let row = |b: usize| &input[2 * b * width..2 * (b + 1) * width];
            match eq.len() {
                2 => self.field.fold_row(out, row(0), [(row(1), &eq[1])], width),
                _ => self.field.fold_row(
                    out,
                    row(0),
                    [(row(1), &eq[1]), (row(2), &eq[2]), (row(3), &eq[3])],
                    width,
                ),
            }
        };
        if to.live == 1 && to.segments == 1 {
            self.fill_tiles(to, dst, dispatch, 1, write);
            // SAFETY: the joined fill above initialized this full live row.
            let row = unsafe { dst[..self.row_words()].assume_init_ref() };
            let terms = self.row_sums([row, pads, pads, pads], dispatch);
            let (message, single) = self.single_terms(to.m, point, terms);
            (message, Some(single))
        } else {
            let (values, quad) = self.pass_tiled(to, dst, pads, point, dispatch, 1, write);
            (TailMessage { values, quad }, None)
        }
    }
}
