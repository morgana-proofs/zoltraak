//! R1CS and the product tree share high-instance and component challenges,
//! then row challenges for as long as both have rows. The Keccak base joins
//! on its high-instance and wire coordinates. Packed profiles normalize low instances last.
use super::*;
use cubic::{Cubic, Row, Weight};
use donor::{__generic as basis, kernels};

const ONE: F128 = F128::ONE;
const ZERO: F128 = F128::ZERO;

fn eq_axes(q: &LocalPoint, low: usize) -> [Vec<F128>; 4] {
    [&q.y[low..], q.z.as_slice(), q.a.as_slice(), &q.y[..low]].map(|v| eq_table(&native_point(v)))
}
pub(super) fn gate_rows(parts: &[Part], start: usize, z: usize, a: usize, low: usize) -> Vec<Row> {
    let count = 1 << low;
    let mut rows = Vec::new();
    for (c, part) in parts.iter().enumerate() {
        let width = part.channels[start..start + 3]
            .iter()
            .map(Vec::len)
            .max()
            .unwrap();
        for j in 0..width {
            for l in 0..count.min(part.n) {
                rows.push(Row {
                    index: ((l << a | j) << z) | c,
                    values: Vec::new(),
                });
            }
        }
    }
    parallel::chunks_mut(&mut rows, 16, |_, chunk| {
        for row in chunk {
            let part = &parts[row.index & ((1 << z) - 1)];
            let j = (row.index >> z) & ((1 << a) - 1);
            let l = row.index >> (z + a);
            let columns = [0, 1, 2].map(|i| part.channels[start + i].get(j));
            row.values = (l..part.n)
                .step_by(count)
                .map(|y| columns.map(|v| v.map_or(ZERO, |v| v.field(y))))
                .collect();
        }
    });
    rows
}
struct PackedRow {
    component: usize,
    row: usize,
    operands: Vec<[u32; 3]>,
}
fn embedded(parts: &[Part]) -> Vec<PackedRow> {
    let jobs: Vec<_> = parts
        .iter()
        .enumerate()
        .flat_map(|(c, part)| {
            let rows = part.channels[3..6].iter().map(Vec::len).max().unwrap();
            (0..rows).map(move |row| (c, part, row))
        })
        .collect();
    parallel::map_collect(jobs.len(), |i| {
        let (component, p, row) = jobs[i];
        let ch = &p.channels[3..6];
        if ch.iter().all(|col| {
            col.get(row)
                .is_none_or(|r| r.bits().iter().all(|&v| v == 0))
        }) {
            return None;
        }
        let mut operands = Vec::with_capacity(p.n.div_ceil(16));
        for block in 0..p.n.div_ceil(512) {
            let [aa, bb, cc] = std::array::from_fn(|j| {
                let mut v = [0; 8];
                if let Some(r) = ch[j].get(row) {
                    let words = &r.bits()[8 * block..];
                    let n = words.len().min(8);
                    v[..n].copy_from_slice(&words[..n]);
                }
                kernels::embed(&v)
            });
            operands.extend(
                aa.into_iter()
                    .zip(bb)
                    .zip(cc)
                    .take(p.n.div_ceil(16) - 32 * block)
                    .map(|((a, b), c)| [a, b, c]),
            );
        }
        Some(PackedRow {
            component,
            row,
            operands,
        })
    })
    .into_iter()
    .flatten()
    .collect()
}
fn rmfe_products(rows: &[PackedRow], w: &Weight) -> Vec<F128> {
    parallel::map_reduce_with_state(
        rows.len(),
        || (),
        || vec![ZERO; 47],
        |(), out, j| {
            let row = &rows[j];
            let scale = w.axes[1][row.component] * w.axes[2][row.row];
            if scale == ZERO {
                return;
            }
            let mut bits = [0u64; 64];
            for (g, block) in row.operands.chunks(32).enumerate() {
                let e: [[u32; 32]; 3] = std::array::from_fn(|j| {
                    std::array::from_fn(|i| block.get(i).map_or(0, |v| v[j]))
                });
                bits[..32].copy_from_slice(&crate::kernels::packed::products(&e[0], &e[1], &e[2]));
                bits[32..].fill(0);
                basis::transpose64(&mut bits);
                let weights = &w.axes[0][32 * g..];
                let n = weights.len().min(block.len());
                // Each 32-bit mask selects the live packs contributing to this coefficient.
                for (j, &mask) in bits[..47].iter().enumerate() {
                    let mut mask = mask as u32;
                    let mut sum = ZERO;
                    while mask != 0 {
                        let i = mask.trailing_zeros() as usize;
                        if i < n {
                            sum += weights[i];
                        }
                        mask &= mask - 1;
                    }
                    out[j] += scale * sum;
                }
            }
        },
        |mut a, b| {
            for (v, w) in a.iter_mut().zip(b) {
                *v += w;
            }
            a
        },
    )
}
fn packed_boolean(
    ps: &mut ProverState,
    s: &Shape,
    parts: &[Part],
    q: &LocalPoint,
) -> (Cubic, [F128; 16]) {
    let rows = embedded(parts);
    let mut axes = eq_axes(q, 4);
    axes[3] = vec![ONE];
    let weight = Weight { scale: ONE, axes };
    ps.add_scalars(&rmfe_products(&rows, &weight));
    ps.grind(grinding_bits(crate::verifier::rmfe::PROJECTION_DEGREE));
    let xi = ps.sample();
    let mu = basis::mu_at(xi);
    let evaluate = basis::PolyEval::new(xi, 3);
    let rows = parallel::map_collect(rows.len(), |i| {
        let r = &rows[i];
        Row {
            index: r.row << s.z() | r.component,
            values: r
                .operands
                .iter()
                .map(|v| v.map(|x| evaluate.eval(&[u64::from(x)])))
                .collect(),
        }
    });
    (
        Cubic::new([s.y() - 4, s.z(), s.a(), 0], rows, weight, mu.iter().sum()),
        mu,
    )
}
fn packed_rs64(
    ps: &mut ProverState,
    s: &Shape,
    parts: &[Part],
    q: &LocalPoint,
) -> (Cubic, Vec<F128>) {
    use crate::verifier::rs64::{LOW, PRODUCT_DEGREE, weights};
    let rows: Vec<rs64::Operands> = parts
        .iter()
        .enumerate()
        .flat_map(|(component, p)| {
            let ch = &p.channels[3..6];
            let rows = ch.iter().map(Vec::len).max().unwrap();
            (0..rows).filter_map(move |row| {
                let words: [&[u64]; 3] =
                    std::array::from_fn(|j| ch[j].get(row).map_or(&[][..], |r| r.bits()));
                words
                    .iter()
                    .any(|w| w.iter().any(|&v| v != 0))
                    .then_some(rs64::Operands {
                        component,
                        row,
                        words,
                    })
            })
        })
        .collect();
    let (packs, rest) = rs64::pack_weights(&native_point(&q.y[LOW..]));
    let zz = eq_table(&native_point(&q.z));
    let aa = eq_table(&native_point(&q.a));
    let sent = tracing::info_span!("RS64 message")
        .in_scope(|| rs64::message(&rows, &rest, |r| zz[r.component] * aa[r.row]));
    ps.add_scalars(&sent);
    ps.grind(grinding_bits(PRODUCT_DEGREE));
    let mu: Vec<F128> = weights(scalar(ps.sample()))
        .into_iter()
        .map(native)
        .collect();
    let folded = tracing::info_span!("RS64 fold").in_scope(|| rs64::fold(&rows, &mu));
    let rows = rows
        .iter()
        .zip(folded)
        .map(|(r, values)| Row {
            index: r.row << s.z() | r.component,
            values,
        })
        .collect();
    let weight = Weight {
        scale: ONE,
        axes: [packs, zz, aa, vec![ONE]],
    };
    (
        Cubic::new([s.y() - LOW, s.z(), s.a(), 0], rows, weight, ONE),
        mu,
    )
}
struct Bus {
    sides: [Cubic; 2],
    order: Vec<F128>,
    round: usize,
    bias: F128,
    mix: F128,
    gamma: Vec<F128>,
}
impl Bus {
    fn message(&self) -> [F128; 4] {
        let a = self.sides[0].message();
        let b = self.sides[1].message();
        let mut msg = std::array::from_fn(|i| a[i] + self.mix * b[i]);
        msg[0] += self.bias * (ONE + self.order[self.round]);
        msg
    }
    fn bind(&mut self, r: F128) {
        self.bias *= ONE + self.order[self.round] + r;
        self.round += 1;
        for side in &mut self.sides {
            side.bind(r);
        }
    }
    fn next(&mut self) {
        for v in &mut self.sides {
            v.next();
        }
    }
}
fn bus(ps: &mut ProverState, s: &Shape, parts: &[Part], low: usize) -> Bus {
    ps.grind(grinding_bits(quadratic::fingerprint_degree(s)));
    let gamma = ps.sample_vec(s.program.tuple_words as usize);
    let beta = ps.sample();
    let upper = s.slot_bits.saturating_sub(1);
    let width = s.program.words();
    let maps = s
        .key
        .maps
        .get()
        .expect("scatter prepares all component maps");
    let mut pairs = Vec::new();
    for side in 0..2 {
        for (c, p) in parts.iter().enumerate().filter(|(_, p)| p.n != 0) {
            let slots = s.program.components[c].slots[side] as usize;
            for parent in 0..slots.div_ceil(2) {
                pairs.push((side, c, parent, p.n, 2 * parent + 1 < slots));
            }
        }
    }
    let mut pairs = parallel::map_collect(pairs.len(), |i| {
        let (side, c, parent, n, has_right) = pairs[i];
        // Every live slot is overwritten by its fingerprint job. A missing
        // sibling is the product identity and needs no column.
        (
            side,
            c,
            parent,
            [vec![ZERO; n], vec![ZERO; if has_right { n } else { 0 }]],
        )
    });
    // Share a single dispatch across components, slots and instance blocks.
    const BLOCK: usize = 2048;
    let mut jobs = Vec::new();
    for (side, c, parent, children) in &mut pairs {
        let slots = s.program.components[*c].slots[*side] as usize;
        for (j, child) in children.iter_mut().enumerate() {
            let slot = 2 * *parent + j;
            if slot < slots {
                for (i, dst) in child.chunks_mut(BLOCK).enumerate() {
                    jobs.push((*c, 6 + *side, slot << width, i * BLOCK, dst));
                }
            }
        }
    }
    parallel::chunks_mut(&mut jobs, 1, |_, job| {
        let (c, channel, row, first, dst) = &mut job[0];
        maps.fingerprints(*c, *channel, *row, &parts[*c], &gamma, beta, *first, dst);
    });
    let jobs: Vec<_> = pairs
        .iter()
        .flat_map(|(side, c, parent, [left, right])| {
            (0..(1 << low).min(left.len()))
                .map(move |l| (*side, ((l << upper | parent) << s.z()) | c, l, left, right))
        })
        .collect();
    let lifted = parallel::map_collect(jobs.len(), |j| {
        let (side, index, l, left, right) = jobs[j];
        let values = (l..left.len())
            .step_by(1 << low)
            .map(|i| {
                let a = left[i] + ONE;
                let b = right.get(i).map_or(ZERO, |&v| v + ONE);
                [a, b, a + b]
            })
            .collect();
        (side, Row { index, values })
    });
    let mut rows: [Vec<Row>; 2] = Default::default();
    for (side, row) in lifted {
        rows[side].push(row);
    }
    let mut products = Vec::new();
    for (_, _, _, [left, right]) in &mut pairs {
        products.extend(left.chunks_mut(BLOCK).zip(right.chunks(BLOCK)));
    }
    parallel::chunks_mut(&mut products, 1, |_, job| {
        let (left, right) = &mut job[0];
        for (v, &r) in left.iter_mut().zip(right.iter()) {
            *v *= r;
        }
    });
    let mut trees: [crate::kernels::product_gkr::Segments; 2] = Default::default();
    for (side, c, parent, [left, _]) in pairs {
        let first = (parent << s.z() | c) << s.y();
        trees[side].push((first, left));
    }
    let (point, _) = tracing::info_span!("Tiled upper product tree")
        .in_scope(|| crate::kernels::product_gkr::prove_products(s.y() + s.z() + upper, trees, ps));
    let mix = ps.sample();
    let (y, rest) = point.split_at(s.y());
    let (z, a) = rest.split_at(s.z());
    let axes = [&y[low..], z, a, &y[..low]].map(eq_table);
    let order = [&y[low..], z, a, &y[..low]].concat();
    let sides = rows.map(|r| {
        let widths = [s.y() - low, s.z(), upper, low];
        let weight = Weight {
            scale: ONE,
            axes: axes.clone(),
        };
        Cubic::new(widths, r, weight, ONE)
    });
    Bus {
        sides,
        mix,
        order,
        bias: ONE + mix,
        round: 0,
        gamma,
    }
}
fn shared(ps: &mut ProverState, messages: &[&[F128]]) -> F128 {
    for m in messages {
        ps.add_scalar(m[0]);
        ps.add_scalars(&m[2..]);
    }
    ps.grind(grinding_bits(
        messages.iter().map(|m| m.len() - 1).max().unwrap() as u128,
    ));
    ps.sample()
}
struct Common {
    schedule: quadratic::Schedule<F128>,
    axis: usize,
    nat: Cubic,
    bit: Cubic,
    bus: Bus,
}
impl Common {
    fn align(&mut self) {
        while self.axis < self.schedule.axis().min(2) {
            self.nat.next();
            self.bit.next();
            self.bus.next();
            self.axis += 1;
        }
    }
    fn round(&mut self, ps: &mut ProverState, k: Option<(&[F128], bool)>) -> F128 {
        let [n, b, p] = self.schedule.active();
        for msg in [
            n.then(|| self.nat.message()),
            b.then(|| self.bit.message()),
            p.then(|| self.bus.message()),
        ]
        .into_iter()
        .flatten()
        {
            ps.add_scalar(msg[0]);
            ps.add_scalars(&msg[2..]);
        }
        if let Some((coeff, normalized)) = k {
            ps.add_round_poly(coeff, normalized);
        } else {
            ps.grind(grinding_bits(3));
        }
        let r = ps.sample();
        if n {
            self.nat.bind(r);
        }
        if b {
            self.bit.bind(r);
        }
        if p {
            self.bus.bind(r);
        }
        self.schedule.push(r);
        self.align();
        r
    }
    fn with_keccak(
        &mut self,
        ps: &mut ProverState,
        axis: crate::verifier::keccak::LayerAxis,
        coeff: &[F128],
        normalized: bool,
    ) -> F128 {
        use crate::verifier::keccak::LayerAxis;
        if self.schedule.keccak_only(axis) {
            return prefix::challenge(ps, axis, coeff, normalized);
        }
        if matches!(axis, LayerAxis::Local) {
            while self.schedule.axis() < 2 {
                self.round(ps, None);
            }
        }
        self.round(ps, Some((coeff, normalized)))
    }
}
fn original_low(
    parts: &[Part],
    a: &[F128],
    z: &[F128],
    high: &[F128],
    scales: &[F128; 3],
) -> Vec<F128> {
    let head = a.len().min(6);
    let mut low = eq_table(&a[..head]);
    low.resize(64, ZERO);
    let fold = crate::kernels::packed::BitColumnWeights::new(&low);
    let aa = eq_table(&a[head..]);
    let zz = eq_table(z);
    let yy = eq_table(high);
    let jobs = parts
        .iter()
        .enumerate()
        .flat_map(|(c, p)| {
            (0..3).flat_map(move |j| {
                p.channels[j + 3]
                    .chunks(64)
                    .enumerate()
                    .map(move |(tile, rows)| (c, j, tile, rows, p.n))
            })
        })
        .collect::<Vec<_>>();
    parallel::map_reduce(
        jobs.len(),
        || [ZERO; 16],
        |i| {
            let (c, j, t, rows, n) = jobs[i];
            let mut total = [ZERO; 16];
            for group in 0..n.div_ceil(64) {
                let mut inputs = [0; 64];
                for (dst, row) in inputs.iter_mut().zip(rows) {
                    *dst = row.bits()[group];
                }
                let sums = fold.fold(&inputs);
                for (h, ch) in sums.as_chunks::<16>().0.iter().enumerate() {
                    if let Some(&w) = yy.get(4 * group + h) {
                        for (d, &v) in total.iter_mut().zip(ch) {
                            *d += w * v;
                        }
                    }
                }
            }
            let scale = aa[t] * zz[c] * scales[j];
            total.map(|v| scale * v)
        },
        |a, b| std::array::from_fn(|i| a[i] + b[i]),
    )
    .to_vec()
}
pub(super) fn prove(
    ps: &mut ProverState,
    s: &Shape,
    parts: &[Part],
    k: Option<prefix::Prefix>,
) -> (
    tensor::Operands,
    Vec<F128>,
    Vec<F128>,
    Option<[keccak::Opening; 2]>,
) {
    let mut random =
        || LocalPoint::from_rounds(scalars(&query(ps, s.a() + s.y() + s.z())), s.a(), s.y());
    let tau = random();
    let q = random();
    let backend = s.program.profile.boolean;
    let low = backend.low();
    let widths = [s.y() - low, s.z(), s.a(), low];
    let weight = Weight {
        scale: ONE,
        axes: eq_axes(&tau, low),
    };
    let nat = if backend == BooleanBackend::Rs64 {
        Cubic::native(widths, parts, weight)
    } else {
        Cubic::new(widths, gate_rows(parts, 0, s.z(), s.a(), low), weight, ONE)
    };
    let (bit, mu) = match backend {
        BooleanBackend::Rmfe16 => {
            let (bit, mu) = tracing::info_span!("Common RMFE projection")
                .in_scope(|| packed_boolean(ps, s, parts, &q));
            (bit, mu.to_vec())
        }
        BooleanBackend::Rs64 => {
            tracing::info_span!("Common RS64 skip").in_scope(|| packed_rs64(ps, s, parts, &q))
        }
        BooleanBackend::Ordinary => (
            Cubic::new(
                [s.y(), s.z(), s.a(), 0],
                gate_rows(parts, 3, s.z(), s.a(), 0),
                Weight {
                    scale: ONE,
                    axes: eq_axes(&q, 0),
                },
                ONE,
            ),
            vec![],
        ),
    };
    let bus = tracing::info_span!("Tiled product preparation").in_scope(|| bus(ps, s, parts, low));
    let mut common = Common {
        schedule: quadratic::Schedule::new(s, low),
        axis: 0,
        nat,
        bit,
        bus,
    };
    common.align();
    let endpoints = k.map(|k| {
        if low == 0 {
            for _ in 0..s.y().min(4) {
                common.round(ps, None);
            }
        }
        tracing::info_span!("Tiled packed Keccak base with R1CS").in_scope(|| {
            k.base(ps, s, |ps, axis, coeff, normalized| {
                common.with_keccak(ps, axis, coeff, normalized)
            })
        })
    });
    while common.schedule.axis() < 3 {
        common.round(ps, None);
    }
    let Common {
        schedule,
        mut nat,
        bit,
        mut bus,
        ..
    } = common;
    let [shared_coords, z, rows] = schedule.points;
    let an = &rows[..s.a()];
    let mut slot = rows[..s.slot_bits.saturating_sub(1)].to_vec();
    ps.add_scalars(&bit.value());
    nat.next();
    bus.next();
    let mut scales = [ZERO; 8];
    let mut lo = vec![];
    if low != 0 {
        let bs = std::array::from_fn(|_| ps.sample());
        let mut norm = if backend == BooleanBackend::Rs64 {
            tracing::info_span!("Common RS64 normalization").in_scope(|| {
                let (aa, zz) = (eq_table(an), eq_table(&z));
                let rows: Vec<(F128, &[u64])> = parts
                    .iter()
                    .enumerate()
                    .flat_map(|(c, p)| {
                        let (aa, zz, bs) = (&aa, &zz, &bs);
                        (0..3).flat_map(move |j| {
                            p.channels[j + 3]
                                .iter()
                                .enumerate()
                                .map(move |(row, bits)| (aa[row] * zz[c] * bs[j], bits.bits()))
                        })
                    })
                    .collect();
                rs64::normalize(&rows, &eq_table(&shared_coords))
            })
        } else {
            tracing::info_span!("Common RMFE normalization")
                .in_scope(|| original_low(parts, an, &z, &shared_coords, &bs))
        };
        let mut weights = mu;
        for _ in 0..low {
            let prod = crate::kernels::sumcheck::product_round(&weights, &norm);
            let r = shared(ps, &[&nat.message(), &prod, &bus.message()]);
            lo.push(r);
            nat.bind(r);
            bus.bind(r);
            poly::fold(&mut norm, r);
            poly::fold(&mut weights, r);
        }
        ps.add_scalar(norm[0]);
        scales[3..6].copy_from_slice(&bs);
    }
    ps.add_scalars(&nat.value());
    for side in &bus.sides {
        let [a, b, _] = side.value();
        ps.add_scalars(&[ONE + a, ONE + b]);
    }
    slot.insert(0, ps.sample());
    for w in &mut scales[..3] {
        *w = ps.sample();
    }
    if low != 0 {
        let a = ps.sample();
        for w in &mut scales[3..6] {
            *w *= a;
        }
    } else {
        for w in &mut scales[3..6] {
            *w = ps.sample();
        }
    }
    for w in &mut scales[6..] {
        *w = ps.sample();
    }
    lo.extend(shared_coords);
    (
        tensor::Operands {
            native: scalars(an),
            boolean: scalars(an),
            slot: scalars(&slot),
            gamma: scalars(&bus.gamma),
            scales: scales.map(scalar),
        },
        lo,
        z,
        endpoints,
    )
}
