//! Native/bit scatter with instance-low columns. Only actual local prefixes
//! and actual instances are stored, including in heterogeneous programs.
use super::*;
use crate::verifier::shape::offset;
use primitives::bit_fold::{BLOCK, BitFold};
use primitives::field::{F64x8, F128x8, Prod8};
#[derive(Clone, Debug)]
pub(super) enum Column {
    Bits(Vec<u64>),
    Words(Vec<F64>),
}
impl Column {
    pub fn new(view: View, n: usize) -> Self {
        match view {
            View::Bit => Self::Bits(vec![0; n.div_ceil(64)]),
            View::Word => Self::Words(vec![F64::ZERO; n]),
        }
    }
}
#[derive(Clone)]
pub(super) enum Values {
    Constant(F128),
    Bits(Vec<u64>),
    Fields(Vec<F128>),
}
impl Values {
    fn zero(bit: bool, n: usize) -> Self {
        if bit {
            Self::Bits(vec![0; n.div_ceil(64)])
        } else {
            Self::Fields(vec![F128::ZERO; n])
        }
    }
    pub fn field(&self, i: usize) -> F128 {
        match self {
            Self::Constant(v) => *v,
            Self::Bits(v) => F128::from(F64((v[i / 64] >> (i % 64)) & 1)),
            Self::Fields(v) => v[i],
        }
    }
    pub fn bits(&self) -> &[u64] {
        match self {
            Self::Bits(v) => v,
            _ => unreachable!(),
        }
    }
}
pub(super) struct Part {
    pub n: usize,
    pub input: Vec<Column>,
    pub channels: [Vec<Values>; 6],
}
enum Map {
    Mixed(Box<Map>, Box<Map>),
    Constant(F128),
    Boolean {
        constant: bool,
        columns: Vec<usize>,
    },
    Native {
        constant: F128,
        terms: Vec<(usize, F128)>,
    },
    Tuple {
        constant: F128,
        blocks: Vec<BitTerms>,
    },
}
enum BitTerms {
    Word(Vec<usize>),
    Small(Vec<(usize, F128)>),
    Weighted(Vec<usize>, crate::kernels::packed::BitColumnWeights),
}
impl Map {
    fn for_component(
        c: &super::super::Component,
        channel: usize,
        constant: F128,
        terms: Vec<(usize, F128)>,
    ) -> Self {
        let Some(prefix) = c.boolean_words else {
            return Self::compile(c.view, channel, constant, terms);
        };
        if (3..6).contains(&channel) {
            return Self::compile(View::Bit, channel, constant, terms);
        }
        let (bits, words): (Vec<_>, Vec<_>) = terms
            .into_iter()
            .partition(|(x, _)| *x < 64 * prefix as usize);
        if bits.is_empty() {
            return Self::compile(View::Word, channel, constant, words);
        }
        let bit = Self::compile(View::Bit, channel, constant, bits);
        if words.is_empty() {
            bit
        } else {
            Self::Mixed(
                Box::new(bit),
                Box::new(Self::compile(View::Word, channel, F128::ZERO, words)),
            )
        }
    }
    fn compile(view: View, channel: usize, constant: F128, terms: Vec<(usize, F128)>) -> Self {
        if (3..6).contains(&channel) {
            return Self::Boolean {
                constant: constant == F128::ONE,
                columns: terms.into_iter().map(|(x, _)| x).collect(),
            };
        }
        if terms.is_empty() {
            return Self::Constant(constant);
        }
        if view == View::Word {
            return Self::Native { constant, terms };
        }
        let blocks = terms
            .chunks(64)
            .map(|terms| {
                if terms.len() <= 4 {
                    return BitTerms::Small(terms.to_vec());
                }
                let columns = terms.iter().map(|&(x, _)| x).collect();
                if terms
                    .iter()
                    .enumerate()
                    .all(|(j, &(_, w))| w == F128::from(F64(1 << j)))
                {
                    return BitTerms::Word(columns);
                }
                let weights: [F128; 64] =
                    std::array::from_fn(|i| terms.get(i).map_or(F128::ZERO, |(_, w)| *w));
                BitTerms::Weighted(
                    columns,
                    crate::kernels::packed::BitColumnWeights::new(&weights),
                )
            })
            .collect();
        Self::Tuple { constant, blocks }
    }
    fn apply(&self, p: &Part, first: usize, n: usize) -> Values {
        // Work chunks start on packed-word boundaries. Only the last can
        // include a partial word. An absent source column is identically zero.
        let bits = |x| {
            let col = p.bits(x);
            col.get(first / 64..first / 64 + n.div_ceil(64))
                .unwrap_or_default()
        };
        match self {
            Self::Mixed(bits, words) => {
                let (Values::Fields(mut a), Values::Fields(b)) =
                    (bits.apply(p, first, n), words.apply(p, first, n))
                else {
                    unreachable!("mixed affine row")
                };
                for (x, y) in a.iter_mut().zip(b) {
                    *x += y;
                }
                Values::Fields(a)
            }
            Self::Constant(v) => Values::Constant(*v),
            Self::Boolean { constant, columns } => {
                let mut out = vec![if *constant { u64::MAX } else { 0 }; n.div_ceil(64)];
                for &x in columns {
                    for (a, &b) in out.iter_mut().zip(bits(x)) {
                        *a ^= b;
                    }
                }
                if !n.is_multiple_of(64) {
                    *out.last_mut().unwrap() &= (1 << (n % 64)) - 1;
                }
                Values::Bits(out)
            }
            Self::Native { constant, terms } => {
                let mut out = vec![*constant; n];
                for &(x, w) in terms {
                    if let Some(Column::Words(col)) = p.input.get(x) {
                        for (a, &b) in out.iter_mut().zip(&col[first..first + n]) {
                            *a += w.mul_base(b);
                        }
                    }
                }
                Values::Fields(out)
            }
            Self::Tuple { constant, blocks } => {
                let mut out = vec![*constant; n];
                for block in blocks {
                    let columns = match block {
                        BitTerms::Small(terms) => {
                            for &(x, w) in terms {
                                for (j, &mask) in bits(x).iter().enumerate() {
                                    let mut mask = mask;
                                    while mask != 0 {
                                        out[64 * j + mask.trailing_zeros() as usize] += w;
                                        mask &= mask - 1;
                                    }
                                }
                            }
                            continue;
                        }
                        BitTerms::Word(c) | BitTerms::Weighted(c, _) => c,
                    };
                    let src = columns.iter().map(|&x| bits(x)).collect::<Vec<_>>();
                    for (j, dst) in out.chunks_mut(64).enumerate() {
                        let mut packed = [0; 64];
                        for (v, c) in packed.iter_mut().zip(&src) {
                            *v = c.get(j).copied().unwrap_or(0);
                        }
                        if let BitTerms::Weighted(_, fold) = block {
                            for (d, v) in dst.iter_mut().zip(fold.fold(&packed)) {
                                *d += v;
                            }
                        } else {
                            donor::__generic::transpose64(&mut packed);
                            for (d, v) in dst.iter_mut().zip(packed) {
                                *d += F128::from(F64(v));
                            }
                        }
                    }
                }
                Values::Fields(out)
            }
        }
    }
}
pub(in crate::verifier) struct PreparedMaps {
    components: Vec<[Vec<Map>; 8]>,
}
impl PreparedMaps {
    fn new(key: &Verifier) -> Self {
        type Terms = (F128, Vec<(usize, F128)>);
        let mut rows: Vec<[Vec<Terms>; 8]> = key
            .program
            .components
            .iter()
            .map(|_| std::array::from_fn(|_| vec![]))
            .collect();
        for e in key.entries() {
            let ch = &mut rows[e.component as usize][e.channel as usize];
            let j = e.row as usize;
            if ch.len() <= j {
                ch.resize_with(j + 1, Default::default);
            }
            let v = native(e.value());
            if v != F128::ZERO {
                if let Some(x) = e.column {
                    ch[j].1.push((x as usize, v));
                } else {
                    ch[j].0 += v;
                }
            }
        }
        let components = rows
            .into_iter()
            .zip(&key.program.components)
            .map(|(rows, c)| {
                let mut rows = rows.into_iter();
                std::array::from_fn(|ch| {
                    rows.next()
                        .unwrap()
                        .into_iter()
                        .map(|(constant, terms)| Map::for_component(c, ch, constant, terms))
                        .collect()
                })
            })
            .collect();
        Self { components }
    }
}
impl PreparedMaps {
    pub(super) fn fingerprints(
        &self,
        c: usize,
        channel: usize,
        row: usize,
        p: &Part,
        gamma: &[F128],
        beta: F128,
        first: usize,
        out: &mut [F128],
    ) {
        let rows = self.components[c][channel].get(row..).unwrap_or_default();
        let mut constant = beta;
        let mut words = Vec::new();
        let mut native = Vec::new();
        let mut fields = Vec::new();
        for (map, &g) in rows.iter().zip(gamma) {
            match map {
                Map::Constant(v) => constant += g * *v,
                Map::Native { constant: v, terms } => {
                    constant += g * *v;
                    for &(x, coefficient) in terms {
                        if let Some(Column::Words(col)) = p.input.get(x) {
                            let weight = if coefficient == F128::ONE {
                                g
                            } else {
                                g * coefficient
                            };
                            native.push((F128x8::splat(weight), &col[first..first + out.len()]));
                        }
                    }
                }
                Map::Tuple {
                    constant: v,
                    blocks,
                } if blocks.iter().all(|b| matches!(b, BitTerms::Word(_))) => {
                    constant += g * *v;
                    for block in blocks {
                        let BitTerms::Word(columns) = block else {
                            unreachable!()
                        };
                        words.push((
                            F128x8::splat(g),
                            columns.iter().map(|&x| p.bits(x)).collect::<Vec<_>>(),
                        ));
                    }
                }
                _ => {
                    let Values::Fields(v) = map.apply(p, first, out.len()) else {
                        unreachable!("tuple coordinate must be a field map")
                    };
                    fields.push((F128x8::splat(g), v));
                }
            }
        }
        // Each transposition produces 64 base-field words. Consume them here
        // and reduce the mixed products once per fingerprint, as in LeanVM's
        // leaf builder. Extension-valued maps keep their full coefficients.
        if words.is_empty() && native.is_empty() && fields.is_empty() {
            out.fill(constant);
            return;
        }
        const INSTANCES: usize = 512;
        for (job, dst) in out.chunks_mut(INSTANCES).enumerate() {
            let start = job * INSTANCES;
            let mut acc = [Prod8::ZERO; INSTANCES / 8];
            let sums = &mut acc[..dst.len().div_ceil(8)];
            for (g, columns) in &words {
                for (b, group) in sums.chunks_mut(8).enumerate() {
                    let mut packed = [0; 64];
                    for (dst, col) in packed.iter_mut().zip(columns) {
                        *dst = col.get((first + start) / 64 + b).copied().unwrap_or(0);
                    }
                    donor::__generic::transpose64(&mut packed);
                    for (sum, v) in group.iter_mut().zip(packed.as_chunks::<8>().0) {
                        *sum ^= g.mul_base_unreduced(F64x8::from_array(&v.map(F64)));
                    }
                }
            }
            for (g, col) in &native {
                let (full, tail) = col[start..][..dst.len()].as_chunks::<8>();
                for (sum, values) in sums.iter_mut().zip(full) {
                    *sum ^= g.mul_base_unreduced(F64x8::from_array(values));
                }
                if !tail.is_empty() {
                    let mut values = [F64::ZERO; 8];
                    values[..tail.len()].copy_from_slice(tail);
                    sums[full.len()] ^= g.mul_base_unreduced(F64x8::from_array(&values));
                }
            }
            for (g, row) in &fields {
                let (full, tail) = row[start..][..dst.len()].as_chunks::<8>();
                for (sum, v) in sums.iter_mut().zip(full) {
                    *sum ^= g.mul_unreduced(F128x8::from_array(v));
                }
                if !tail.is_empty() {
                    let mut v = [F128::ZERO; 8];
                    v[..tail.len()].copy_from_slice(tail);
                    sums[full.len()] ^= g.mul_unreduced(F128x8::from_array(&v));
                }
            }
            for (d, sum) in dst.chunks_mut(8).zip(sums) {
                let v = F128x8::splat(constant) + sum.reduce_lanes();
                d.copy_from_slice(&v.to_array()[..d.len()]);
            }
        }
    }
}
pub(super) fn scatter(s: &Shape, source: &[u64]) -> Vec<Part> {
    let maps = s.key.maps.get_or_init(|| PreparedMaps::new(s.key));
    let mut width = vec![0; s.program.components.len()];
    for tile in &s.header.tiles {
        let x = tile.local.offset as usize + (1 << tile.local.free_bits);
        let i = tile.component as usize;
        width[i] = width[i].max(x);
    }
    let mut parts = s
        .program
        .components
        .iter()
        .enumerate()
        .map(|(i, c)| {
            let n = s.statement.counts[i] as usize;
            Part {
                n,
                input: (0..if n == 0 { 0 } else { width[i] })
                    .map(|x| Column::new(c.view_at(x as u64), 0))
                    .collect(),
                channels: std::array::from_fn(|j| {
                    (0..if n == 0 {
                        0
                    } else {
                        maps.components[i][j].len()
                    })
                        .map(|_| Values::zero((3..6).contains(&j), 0))
                        .collect()
                }),
            }
        })
        .collect::<Vec<_>>();
    // Group by destination columns so allocation and writes happen on the same
    // worker. Tiles with the same instance exponent may overlap and add by XOR.
    const COLUMNS: usize = 32;
    let mut groups: Vec<_> = width
        .iter()
        .map(|&w| vec![Vec::new(); w.div_ceil(COLUMNS)])
        .collect();
    for t in &s.header.tiles {
        let start = t.local.offset as usize;
        let end = start + (1usize << t.local.free_bits);
        for group in &mut groups[t.component as usize][start / COLUMNS..end.div_ceil(COLUMNS)] {
            group.push(t);
        }
    }
    let mut jobs = Vec::new();
    for (p, groups) in parts.iter_mut().zip(&groups) {
        for (g, (cols, tiles)) in p.input.chunks_mut(COLUMNS).zip(groups).enumerate() {
            jobs.push((g * COLUMNS, p.n, cols, tiles));
        }
    }
    parallel::chunks_mut(&mut jobs, 1, |_, job| {
        let (first, count, columns, tiles) = &mut job[0];
        for (i, column) in columns.iter_mut().enumerate() {
            let x = *first + i;
            let (out, bit): (&mut [u64], _) = match column {
                Column::Bits(bits) => {
                    if tiles.is_empty() {
                        continue;
                    }
                    bits.resize(count.div_ceil(64), 0);
                    (bits, true)
                }
                Column::Words(words) => {
                    words.resize(*count, F64::ZERO);
                    (primitives::cast_slice_mut(words), false)
                }
            };
            let mut seen = 0u64;
            for t in tiles.iter() {
                let start = t.local.offset as usize;
                if x < start || x - start >= 1 << t.local.free_bits {
                    continue;
                }
                let b = usize::from(t.instance_bits);
                let n = 1usize << b;
                let y = offset(*count as u64, b) as usize;
                let base = (t.source_offset as usize) >> (6 * usize::from(!bit));
                let j = base + n * (x - start);
                if bit && n < 64 {
                    let w = source.get(j / 64).copied().unwrap_or_default();
                    out[y / 64] ^= ((w >> (j % 64)) & ((1u64 << n) - 1)) << (y % 64);
                    continue;
                }
                let shift = 6 * usize::from(bit);
                let src = source.get(j >> shift..).unwrap_or_default();
                let len = src.len().min(n >> shift);
                let dst = &mut out[y >> shift..][..len];
                if seen & (1 << b) == 0 {
                    dst.copy_from_slice(&src[..len]);
                } else {
                    for (d, w) in dst.iter_mut().zip(src) {
                        *d ^= w;
                    }
                }
                seen |= 1 << b;
            }
        }
    });
    let jobs =
        maps.components
            .iter()
            .enumerate()
            .filter(|(c, _)| parts[*c].n != 0)
            .flat_map(|(c, chs)| {
                chs[..6].iter().enumerate().flat_map(move |(j, rows)| {
                    rows.iter().enumerate().map(move |(r, f)| (c, j, r, f))
                })
            })
            .collect::<Vec<_>>();
    let values = parallel::map_collect(jobs.len(), |i| {
        let (c, _, _, f) = jobs[i];
        f.apply(&parts[c], 0, parts[c].n)
    });
    for ((c, j, r, _), v) in jobs.into_iter().zip(values) {
        parts[c].channels[j][r] = v;
    }
    parts
}
/// Factor instance equality into a shared 256-bit row lookup and one
/// multiplier per row. Each packed column is already in the donor's row order.
pub(super) struct InstanceProjection {
    low: BitFold,
    high: Vec<F128>,
}
impl InstanceProjection {
    pub fn new(point: &[F128]) -> Self {
        let (low, high) = point.split_at(8.min(point.len()));
        let mut eq = eq_table(low);
        eq.resize(256, F128::ZERO);
        Self {
            low: BitFold::new(&eq),
            high: eq_table(high),
        }
    }

    fn column(&self, words: &[u64]) -> F128 {
        let mut result = F128::ZERO;
        for (i, group) in words.chunks(4 * BLOCK).enumerate() {
            let n = group.len().div_ceil(4);
            let mut partial = [F128::ZERO; BLOCK];
            #[cfg(target_endian = "little")]
            if group.len().is_multiple_of(4) {
                let rows: &[[u8; 32]] = primitives::cast_slice(group);
                self.low.fold_block(rows, &mut partial);
                result += poly::dot(&self.high[i * BLOCK..], &partial[..n]);
                continue;
            }
            let mut rows = [[0; 32]; BLOCK];
            for (dst, words) in rows.iter_mut().zip(group.chunks(4)) {
                Self::copy_words(dst, words);
            }
            self.low.fold_block(&rows[..n], &mut partial);
            result += poly::dot(&self.high[i * BLOCK..], &partial[..n]);
        }
        result
    }

    fn copy_words(dst: &mut [u8; 32], words: &[u64]) {
        for (dst, w) in dst.as_chunks_mut::<8>().0.iter_mut().zip(words) {
            *dst = w.to_le_bytes();
        }
    }

    fn columns(&self, cols: &[Column], n: usize) -> Vec<F128> {
        fn bits(col: &Column) -> &[u64] {
            match col {
                Column::Bits(v) => v,
                _ => unreachable!(),
            }
        }
        if n > 256 {
            return parallel::map_collect(cols.len(), |j| self.column(bits(&cols[j])));
        }
        // A short column fits in one row. Fill the donor block with neighboring
        // columns and apply their common high-coordinate weight once per output.
        let mut out = vec![F128::ZERO; cols.len()];
        parallel::chunks_mut(&mut out, BLOCK, |i, dst| {
            let mut rows = [[0; 32]; BLOCK];
            for (row, col) in rows.iter_mut().zip(&cols[i * BLOCK..][..dst.len()]) {
                Self::copy_words(row, bits(col));
            }
            let mut v = [F128::ZERO; BLOCK];
            self.low.fold_block(&rows[..dst.len()], &mut v);
            for (dst, v) in dst.iter_mut().zip(v) {
                *dst = self.high[0] * v;
            }
        });
        out
    }
}
impl Part {
    fn bits(&self, x: usize) -> &[u64] {
        match self.input.get(x) {
            Some(Column::Bits(v)) => v,
            None => &[],
            _ => unreachable!("bit map on native input"),
        }
    }

    pub fn bit_projections(
        &self,
        start: usize,
        width: usize,
        map: &InstanceProjection,
    ) -> Vec<F128> {
        let cols = self.input.get(start..).unwrap_or_default();
        map.columns(&cols[..cols.len().min(width)], self.n)
    }
    pub fn projections(&self, eq: &[F128], map: &InstanceProjection, limit: usize) -> Vec<F128> {
        let columns = &self.input[..self.input.len().min(limit)];
        let split = columns.partition_point(|c| matches!(c, Column::Bits(_)));
        let mut out = map.columns(&columns[..split], self.n);
        out.extend(columns[split..].iter().map(|col| {
            let Column::Words(words) = col else {
                unreachable!("native frame suffix")
            };
            eq.iter()
                .zip(words)
                .map(|(&w, &x)| w.mul_base(x))
                .sum::<F128>()
        }));
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn streamed_fingerprints_match_the_affine_maps() {
        let terms: [Vec<(usize, F128)>; 4] = [
            (0..70)
                .map(|j| (91 - j, F128::from(F64(1 << (j % 64)))))
                .collect(),
            (0..61)
                .map(|j| (3 * j, F128::new(13 + j as u64, 29)))
                .collect(),
            vec![(2, F128::ONE), (6, F128::new(1, 9))],
            vec![],
        ];
        let constants = [F128::new(3, 7), F128::ZERO, F128::ONE, F128::new(99, 5)];
        let gamma = [
            F128::new(8, 1),
            F128::new(3, 6),
            F128::new(2, 7),
            F128::new(3, 11),
        ];
        let beta = F128::new(15, 4);
        let word =
            |x: usize, j: usize| ((x * 13 + j * 19 + 37) as u64).wrapping_mul(0x513fcb82c2b4715d);
        for n in [1usize, 63, 65, 511, 513, 1025] {
            for view in [View::Bit, View::Word] {
                let component = std::array::from_fn(|ch| {
                    if ch == 6 {
                        (0..4)
                            .map(|j| Map::compile(view, ch, constants[j], terms[j].clone()))
                            .collect()
                    } else {
                        vec![]
                    }
                });
                let maps = PreparedMaps {
                    components: vec![component],
                };
                // Some referenced columns lie beyond the written local prefix.
                let input = (0..80)
                    .map(|x| match view {
                        View::Word => Column::Words((0..n).map(|j| F64(word(x, j))).collect()),
                        View::Bit => Column::Bits(
                            (0..n.div_ceil(64))
                                .map(|j| {
                                    let live = (n - 64 * j).min(64);
                                    word(x, j) & (u64::MAX >> (64 - live))
                                })
                                .collect(),
                        ),
                    })
                    .collect();
                let part = Part {
                    n,
                    input,
                    channels: Default::default(),
                };
                let mut values = vec![F128::ZERO; n];
                for (i, dst) in values.chunks_mut(512).enumerate() {
                    maps.fingerprints(0, 6, 0, &part, &gamma, beta, 512 * i, dst);
                }
                for (i, v) in values.into_iter().enumerate() {
                    let mut expected = beta;
                    for j in 0..4 {
                        let mut coord = constants[j];
                        for &(x, w) in &terms[j] {
                            if x < 80 {
                                let k = match view {
                                    View::Word => word(x, i),
                                    View::Bit => word(x, i / 64) >> (i % 64) & 1,
                                };
                                coord += w.mul_base(F64(k));
                            }
                        }
                        expected += gamma[j] * coord;
                    }
                    assert_eq!(v, expected);
                }
            }
        }
    }

    #[test]
    fn factored_instance_projections_keep_the_high_weight_and_partial_rows() {
        let point: Vec<_> = (0..15).map(|i| F128::new(7 * i + 11, 9 * i + 37)).collect();
        for (n, dimensions) in [
            (1, 0),
            (3, 2),
            (17, 12),
            (97, 7),
            (256, 8),
            (257, 11),
            (1025, 11),
            (16401, 15),
        ] {
            let point = &point[..dimensions];
            let eq = eq_table(point);
            let map = InstanceProjection::new(point);
            let cols: Vec<_> = (0..5)
                .map(|j| {
                    let mut v: Vec<_> = (0..usize::div_ceil(n, 64))
                        .map(|i| ((71 * i + 13 * j + 3) as u64).wrapping_mul(0xabec8319f5175673))
                        .collect();
                    if n % 64 != 0 {
                        *v.last_mut().unwrap() &= (1 << (n % 64)) - 1;
                    }
                    Column::Bits(v)
                })
                .collect();
            let expected: Vec<_> = cols
                .iter()
                .map(|col| {
                    let Column::Bits(v) = col else { unreachable!() };
                    (0..n)
                        .filter(|&i| v[i / 64] >> (i % 64) & 1 != 0)
                        .map(|i| eq[i])
                        .sum::<F128>()
                })
                .collect();
            assert_eq!(map.columns(&cols, n), expected);
        }
    }
}
