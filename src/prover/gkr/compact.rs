// SPDX-License-Identifier: MIT OR Apache-2.0
//! Sixteen-instance storage with the existing RMFE reduction and donor arithmetic.
//! Public zero extension retains the verifier's original instance domain.

use super::column_fold::{ColumnFold, MIN_WEIGHTS};
use super::layer::Tail;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
))]
use super::operands::Operand;
use super::operands::OperandLayout;
use super::witness::CompactCircuit;
use super::{PowerField, QuadraticLayerProver, SKIP, Scratch, TERNARY, TailMessage, eq_prefix};
use donor::__generic::mu_at;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
))]
use donor::__generic::{PolyEval, add_mul};
use donor::rmfe::RMFE;
use primitives::{field::F128, multilinear::poly_eval};
use std::{cell::RefCell, rc::Rc, sync::Arc};

mod skip;
mod tail;

fn mixed_patterns(group: usize) -> Vec<usize> {
    if group == 16 {
        return super::kernels::mixed_points().to_vec();
    }
    let k = group.ilog2();
    (0..3usize.pow(k))
        .filter(|&p| (0..k).any(|i| p / 3usize.pow(i) % 3 == 2))
        .collect()
}

/// The measured donor CLMUL input adapter, generalized to affine views.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
))]
#[inline(always)]
unsafe fn operand(pool: &[u32], view: &[Operand], q: usize) -> super::clmul::V {
    use super::clmul::{V, Vector};
    unsafe {
        #[cfg(target_feature = "vpclmulqdq")]
        {
            use core::arch::x86_64::*;
            #[cfg(target_feature = "avx512f")]
            let value = {
                let indices: [usize; 8] = std::array::from_fn(|k| view[q + k].source);
                _mm512_cvtepu32_epi64(_mm512_i64gather_epi32::<4>(
                    _mm512_loadu_si512(indices.as_ptr().cast()),
                    pool.as_ptr().cast(),
                ))
            };
            #[cfg(not(target_feature = "avx512f"))]
            let value = {
                let indices: [usize; 4] = std::array::from_fn(|k| view[q + k].source);
                _mm256_cvtepu32_epi64(_mm256_i64gather_epi32::<4>(
                    pool.as_ptr().cast(),
                    _mm256_loadu_si256(indices.as_ptr().cast()),
                ))
            };
            let constants: [u64; 8] = std::array::from_fn(|k| {
                if k < 2 * V::N && view[q + k].constant {
                    u64::from(pool[0])
                } else {
                    0
                }
            });
            value.xor(V::load(constants.as_ptr()))
        }
        #[cfg(not(target_feature = "vpclmulqdq"))]
        {
            let values: [u32; 2] = std::array::from_fn(|k| {
                pool[view[q + k].source] ^ if view[q + k].constant { pool[0] } else { 0 }
            });
            V::load_packs(values.as_ptr())
        }
    }
}

/// Same A*B+C loop as kernels::products_clmul; lanes cover wires instead of neighboring packs.
fn products<const LINEAR: bool>(
    pool: &[u32],
    layout: &OperandLayout,
    start: usize,
    out: &mut [u64; 64],
) {
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "pclmulqdq"
    ))]
    {
        use super::clmul::{V, Vector};
        let ones = V::splat(u64::from(RMFE.ones));
        for q in (0..64).step_by(2 * V::N) {
            // SAFETY: pools and views are compiler-owned, padded to64 positions; all vector accesses fit.
            unsafe {
                let a = operand(pool, &layout.views[0], start + q);
                let b = operand(pool, &layout.views[1], start + q);
                let (mut even, mut odd) = (a.clmul::<0x00>(b), a.clmul::<0x11>(b));
                if LINEAR {
                    let c = operand(pool, &layout.views[2], start + q);
                    even = even.xor(c.clmul::<0x00>(ones));
                    odd = odd.xor(c.clmul::<0x11>(ones));
                }
                V::store(out.as_mut_ptr().add(q), even.unpacklo(odd));
            }
        }
    }
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "pclmulqdq"
    )))]
    for (q, out) in out.iter_mut().enumerate() {
        use primitives::field::gf2_64::mul_wide;
        let v = |side: usize| {
            let v = layout.views[side][start + q];
            pool[v.source] ^ if v.constant { pool[0] } else { 0 }
        };
        *out = mul_wide(u64::from(v(0)), u64::from(v(1))) as u64;
        if LINEAR {
            *out ^= mul_wide(u64::from(v(2)), u64::from(RMFE.ones)) as u64;
        }
    }
}

struct WireFold {
    tiles: Vec<(usize, ColumnFold)>,
}
impl WireFold {
    fn fold<const LINEAR: bool>(
        &self,
        pool: &[u32],
        layout: &OperandLayout,
        tiles: std::ops::Range<usize>,
    ) -> [F128; 47] {
        let mut sums = [F128::ZERO; 64];
        for (start, fold) in &self.tiles[tiles] {
            let mut p = [0u64; 64];
            products::<LINEAR>(pool, layout, *start, &mut p);
            let mut cols = [[0u8; 64]; 8];
            for (col, words) in cols.iter_mut().zip(p.as_chunks::<8>().0) {
                let bytes: &[u8; 64] = primitives::cast_slice(words).try_into().unwrap();
                primitives::bits::bit_transpose_64bytes(bytes, col);
            }
            let mut values = [F128::ZERO; 64];
            fold.fold_columns(&cols, &mut values);
            for (sum, value) in sums.iter_mut().zip(values) {
                *sum += value;
            }
        }
        std::array::from_fn(|i| sums[i])
    }
}

pub struct CompactLayer {
    source: Arc<CompactCircuit>,
    index: usize,
    scratch: Rc<RefCell<Scratch>>,
    weights: Vec<F128>,
    point: Vec<F128>,
    binary: Vec<[F128; 47]>,
    ab: Vec<[F128; 47]>,
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "gfni"
    )))]
    fold: Option<WireFold>,
    field: Option<Arc<PowerField>>,
    s: F128,
    tail: Option<Tail>,
}
impl CompactLayer {
    pub fn new(source: Arc<CompactCircuit>, index: usize, scratch: Rc<RefCell<Scratch>>) -> Self {
        Self {
            source,
            index,
            scratch,
            weights: Vec::new(),
            point: Vec::new(),
            binary: Vec::new(),
            ab: Vec::new(),
            #[cfg(not(all(
                target_arch = "x86_64",
                target_feature = "avx2",
                target_feature = "gfni"
            )))]
            fold: None,
            field: None,
            s: F128::ZERO,
            tail: None,
        }
    }

    /// One wire-map queue and one pack/tile queue for all participating components.
    /// These jobs contain immutable kernel inputs, never component callbacks or Rc state.
    pub(super) fn products(
        layers: &mut [(usize, &mut Self)],
        weights: &[Vec<F128>],
        point: &[F128],
    ) -> [F128; 47] {
        let _span = tracing::info_span!("R1CS product").entered();
        for (c, layer) in layers.iter_mut() {
            layer.weights = weights[*c].clone();
            layer
                .weights
                .resize(layer.source.widths[layer.index], F128::ZERO);
            layer.point = point.to_vec();
        }
        struct Input<'a> {
            source: &'a CompactCircuit,
            index: usize,
            layout: Arc<OperandLayout>,
            weights: &'a [F128],
        }
        let inputs = layers
            .iter()
            .map(|(_, l)| Input {
                source: &l.source,
                index: l.index,
                layout: l.source.layout(l.index),
                weights: &l.weights,
            })
            .collect::<Vec<_>>();
        let tiles = inputs
            .iter()
            .enumerate()
            .flat_map(|(c, input)| {
                input
                    .weights
                    .as_chunks::<64>()
                    .0
                    .iter()
                    .enumerate()
                    .filter(|(_, w)| w.iter().any(|&w| w != F128::ZERO))
                    .map(move |(tile, _)| (c, tile))
            })
            .collect::<Vec<_>>();
        let maps = parallel::map_collect(tiles.len(), |i| {
            let (c, tile) = tiles[i];
            ColumnFold::new(&inputs[c].weights[64 * tile..][..64])
        });
        let mut folds = inputs
            .iter()
            .map(|_| WireFold { tiles: Vec::new() })
            .collect::<Vec<_>>();
        for ((c, tile), map) in tiles.into_iter().zip(maps) {
            folds[c].tiles.push((64 * tile, map));
        }
        // Split wire tiles only when the pack jobs do not already fill the pool.
        // This bounds partial responses by the worker fan-out rather than gates*instances.
        let packs: usize = inputs.iter().map(|i| i.source.written()).sum();
        let workers = parallel::num_threads();
        let fanout = (if workers == 1 { 1 } else { 2 * workers }).div_ceil(packs.max(1));
        let parts = folds
            .iter()
            .map(|fold| fanout.min(fold.tiles.len().max(1)))
            .collect::<Vec<_>>();
        let jobs = inputs
            .iter()
            .enumerate()
            .flat_map(|(c, input)| {
                let parts = parts[c];
                (0..input.source.written())
                    .flat_map(move |g| (0..parts).map(move |part| (c, g, part)))
            })
            .collect::<Vec<_>>();
        let workspace = inputs
            .iter()
            .map(|i| i.layout.pool_width)
            .max()
            .unwrap_or(0);
        let values = super::witness::map_collect_with_state(
            jobs.len(),
            || vec![0u32; workspace],
            |pool, i| {
                let (c, g, part) = jobs[i];
                let input = &inputs[c];
                for (out, &v) in pool.iter_mut().zip(input.source.pool(input.index, g)) {
                    *out = RMFE.embed(v);
                }
                let n = folds[c].tiles.len();
                let work = n * part / parts[c]..n * (part + 1) / parts[c];
                let p = folds[c].fold::<true>(pool, &input.layout, work.clone());
                let ab = (input.source.written() % 16 <= 8
                    && g >= input.source.written() / 16 * 16)
                    .then(|| folds[c].fold::<false>(pool, &input.layout, work));
                (p, ab)
            },
        );
        // Restore each component's original packed values before the common projection.
        for (_, layer) in layers.iter_mut() {
            layer.binary = vec![[F128::ZERO; 47]; layer.source.written()];
            layer.ab = if layer.source.written() % 16 <= 8 {
                vec![[F128::ZERO; 47]; layer.source.written() % 16]
            } else {
                vec![]
            };
        }
        for ((c, g, _), (p, ab)) in jobs.into_iter().zip(values) {
            let layer = &mut layers[c].1;
            for (out, v) in layer.binary[g].iter_mut().zip(p) {
                *out += v;
            }
            if let Some(ab) = ab {
                let offset = layer.source.written() / 16 * 16;
                for (out, v) in layer.ab[g - offset].iter_mut().zip(ab) {
                    *out += v;
                }
            }
        }
        #[cfg(not(all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "gfni"
        )))]
        for ((_, layer), fold) in layers.iter_mut().zip(folds) {
            layer.fold = Some(fold);
        }
        let mut sum = [F128::ZERO; 47];
        for (_, layer) in layers {
            let eq = eq_prefix(point, layer.source.written());
            for (p, e) in layer.binary.iter().zip(eq) {
                for (out, v) in sum.iter_mut().zip(p) {
                    *out += e * *v;
                }
            }
        }
        sum
    }

    fn skip_sums(
        &self,
        s: F128,
        group_weights: &[F128],
        full_mixed: Vec<F128>,
        last_mixed: Vec<F128>,
    ) -> Vec<F128> {
        let full = self.source.written() / 16;
        let partial = self.source.written() % 16;
        let mut sums = vec![F128::ZERO; TERNARY];
        for (q, p) in self.binary.iter().enumerate() {
            sums[super::layer::ternary(q % 16)] += group_weights[q / 16] * poly_eval(p, s);
        }
        for (pattern, value) in mixed_patterns(16).into_iter().zip(full_mixed) {
            sums[pattern] += value;
        }
        if partial != 0 {
            let group = partial.next_power_of_two();
            let k = group.ilog2() as usize;
            let mut low = vec![F128::ZERO; 3usize.pow(k as u32)];
            for (p, v) in mixed_patterns(group).into_iter().zip(last_mixed) {
                low[p] = v;
            }
            let ab = self.ab.iter().map(|p| poly_eval(p, s)).collect::<Vec<_>>();
            for (pattern, out) in sums.iter_mut().enumerate() {
                let digits: [usize; 4] =
                    std::array::from_fn(|i| pattern / 3usize.pow(i as u32) % 3);
                if !digits.contains(&2) || digits[k..].contains(&1) {
                    continue;
                }
                let p = pattern % 3usize.pow(k as u32);
                if digits[..k].contains(&2) {
                    *out += low[p];
                } else {
                    let q = (0..k).map(|i| digits[i] << i).sum::<usize>();
                    *out += group_weights[full] * ab.get(q).copied().unwrap_or(F128::ZERO);
                }
            }
        }
        sums
    }
}

impl QuadraticLayerProver for CompactLayer {
    fn local_kernel(&self) -> bool {
        true
    }
    fn compact(&mut self) -> Option<&mut Self> {
        Some(self)
    }
    fn product(&mut self, weights: &[F128], point: &[F128]) -> [F128; 47] {
        Self::products(&mut [(0, self)], &[weights.to_vec()], point)
    }
    fn skip(&mut self, field: Arc<PowerField>, s: F128) -> Vec<F128> {
        Self::skips(&mut [(0, self)], field, s)
    }
    fn start_tail(&mut self, challenges: &[F128]) -> TailMessage {
        Self::start_tails(&mut [(0, self)], challenges)
    }
    fn bind_tail(&mut self, challenges: &[F128], later: &[F128]) -> TailMessage {
        Self::fold_tails(&mut [(0, self)], challenges, later)
    }
    fn terminal(&self) -> [Vec<F128>; 3] {
        self.tail.as_ref().unwrap().terminal()
    }
}

/// Compose embedding, head fold and power-basis conversion before the donor byte-map pass.
struct TableMaps {
    fold: ColumnFold,
    chunks: usize,
    group: usize,
}
impl TableMaps {
    fn new(field: &PowerField, s: F128, challenges: &[F128], group: usize) -> Self {
        let k = group.ilog2() as usize;
        let eq = eq_prefix(challenges, group);
        let mu = mu_at(s);
        let mut images = Vec::with_capacity(16 * group);
        for &e in &eq {
            for &m in &mu {
                images.push(F128::from_limbs(field.to_poly(e * m)));
            }
        }
        debug_assert_eq!(challenges.len(), 4);
        debug_assert!(k <= 4);
        images.resize(images.len().max(MIN_WEIGHTS), F128::ZERO);
        Self {
            chunks: images.len() / 8,
            fold: ColumnFold::new(&images),
            group,
        }
    }
    fn row(
        &self,
        source: &CompactCircuit,
        index: usize,
        begin: usize,
        out: &mut [u64],
        bits: usize,
    ) {
        for j in (0..bits).step_by(64) {
            let mut rows = [[0u64; 4]; 64];
            for q in 0..self.group {
                if begin + q >= source.written() {
                    break;
                }
                for (r, &v) in rows
                    .iter_mut()
                    .zip(&source.pool(index, begin + q)[j..j + 64])
                {
                    r[q / 4] |= u64::from(v) << (16 * (q % 4));
                }
            }
            let mut columns = [[0u8; 64]; 32];
            word_columns(&rows, &mut columns);
            let mut values = [F128::ZERO; 64];
            match self.chunks {
                2 => self
                    .fold
                    .fold_columns::<2>(columns[..2].try_into().unwrap(), &mut values),
                4 => self
                    .fold
                    .fold_columns::<4>(columns[..4].try_into().unwrap(), &mut values),
                8 => self
                    .fold
                    .fold_columns::<8>(columns[..8].try_into().unwrap(), &mut values),
                16 => self
                    .fold
                    .fold_columns::<16>(columns[..16].try_into().unwrap(), &mut values),
                32 => self.fold.fold_columns(&columns, &mut values),
                _ => unreachable!(),
            }
            for (i, value) in values.iter().enumerate() {
                let [a, b] = value.to_limbs();
                out[j + i] = a;
                out[bits + j + i] = b;
            }
        }
    }
}

// Copied from experiments/keccak_layout::kernels::word_columns: donor in-register byte transpose.
fn word_columns(rows: &[[u64; 4]; 64], out: &mut [[u8; 64]; 32]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        use core::arch::x86_64::*;
        for block in 0..4 {
            let mut regs = std::array::from_fn::<_, 16, _>(|r| {
                primitives::load_at::<u64, __m256i>(&rows[16 * block + r], 0)
            });
            // SAFETY: compiled only with AVX2; donor's fixed sixteen-register transpose.
            unsafe {
                primitives::bits::transpose_bytes16x16_per_lane256(&mut regs);
            }
            for (byte, reg) in regs.into_iter().enumerate() {
                // SAFETY: each store owns a sixteen-byte column segment.
                unsafe {
                    _mm_storeu_si128(
                        out[byte].as_mut_ptr().add(16 * block).cast(),
                        _mm256_castsi256_si128(reg),
                    );
                    _mm_storeu_si128(
                        out[16 + byte].as_mut_ptr().add(16 * block).cast(),
                        _mm256_extracti128_si256::<1>(reg),
                    );
                }
            }
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    for (r, row) in rows.iter().enumerate() {
        for byte in 0..32 {
            out[byte][r] = (row[byte / 8] >> (8 * (byte % 8))) as u8;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        NativeQuadraticLayer,
        witness::{CompiledCircuit, PackedCircuit},
    };
    use super::*;
    use crate::description::{AffineBit, Component, Layer};
    use primitives::field::F64;

    fn component() -> Component {
        let mut input = 64;
        let layers = [65, 17]
            .into_iter()
            .map(|width| {
                let left = (0..width)
                    .map(|j| {
                        AffineBit::wire(((3 * j + 7) % input) as u32)
                            .xor(AffineBit::constant(j % 3 == 0))
                    })
                    .collect();
                let right = (0..width)
                    .map(|j| {
                        if j % 7 == 0 {
                            AffineBit::constant(j % 2 == 0)
                        } else {
                            AffineBit::wire(((7 * j + 1) % input) as u32)
                        }
                    })
                    .collect();
                let add = (0..width)
                    .map(|j| {
                        AffineBit::wire(((11 * j + 3) % input) as u32)
                            .xor(AffineBit::constant(j % 5 == 0))
                    })
                    .collect();
                input = width;
                Layer { left, right, add }
            })
            .collect();
        Component {
            relation: Default::default(),
            witness_words: 1,
            initial: (0..64)
                .map(|j| AffineBit::wire(j).xor(AffineBit::constant(j % 2 == 0)))
                .collect(),
            layers,
            residual: vec![AffineBit::wire(0).xor(AffineBit::wire(17))],
            left: Vec::new(),
            right: Vec::new(),
        }
    }
    fn same(a: TailMessage, b: TailMessage) {
        assert_eq!(a.values, b.values);
        assert_eq!(a.quad.map(|q| q.0), b.quad.map(|q| q.0));
    }
    #[test]
    fn heterogeneous_component_jobs_match_independent_wide_kernels() {
        let counts = [1usize, 17, 33, 65, 129, 255, 257, 513];
        let plans = counts
            .iter()
            .enumerate()
            .map(|(c, _)| {
                let mut component = component();
                component.layers.truncate(1);
                let width = [1, 7, 17, 64, 65][c % 5];
                let layer = &mut component.layers[0];
                layer.left.truncate(width);
                layer.right.truncate(width);
                layer.add.truncate(width);
                component.residual = vec![AffineBit::default()];
                Arc::new(CompiledCircuit::new(&component))
            })
            .collect::<Vec<_>>();
        let words = counts
            .iter()
            .enumerate()
            .map(|(c, &count)| {
                (0..count)
                    .map(|i| {
                        vec![F64(
                            (i as u64 + 19 * c as u64 + 3).wrapping_mul(0xd1342543de82ef95)
                        )]
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let inputs = plans
            .iter()
            .zip(&words)
            .map(|(plan, words)| {
                (
                    plan.clone(),
                    words.iter().map(Vec::as_slice).collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>();
        let circuits = CompactCircuit::generate_many(&inputs);
        let mut compact = Vec::new();
        let mut wide = Vec::new();
        for ((plan, inputs), circuit) in inputs.iter().zip(circuits) {
            let independent = CompactCircuit::generate(plan.clone(), inputs);
            assert_eq!(circuit.count, independent.count);
            for g in 0..circuit.written() {
                assert_eq!(circuit.input(g), independent.input(g));
                assert_eq!(circuit.pool(0, g), independent.pool(0, g));
            }
            let source = Arc::new(circuit);
            compact.push(CompactLayer::new(
                source.clone(),
                0,
                Rc::new(RefCell::new(Scratch::new(
                    source.max_pool_width(),
                    source.written().div_ceil(16),
                ))),
            ));
            let source = Arc::new(PackedCircuit::generate(plan.clone(), inputs));
            wide.push(NativeQuadraticLayer::new(
                source.clone(),
                0,
                Rc::new(RefCell::new(Scratch::new(
                    source.max_pool_width(),
                    2 * source.written(),
                ))),
            ));
        }
        let point = (0..9)
            .map(|i| F128::new(i + 7, 3 * i + 11))
            .collect::<Vec<_>>();
        let weights = compact
            .iter()
            .enumerate()
            .map(|(c, l)| {
                (0..l.source.layout(0).gates)
                    .map(|i| F128::new(13 * i as u64 + 3, 7 * c as u64 + 1))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let mut expected = [F128::ZERO; 47];
        for (layer, weights) in wide.iter_mut().zip(&weights) {
            for (out, v) in expected.iter_mut().zip(layer.product(weights, &point)) {
                *out += v;
            }
        }
        let mut layers = compact.iter_mut().enumerate().collect::<Vec<_>>();
        assert_eq!(
            CompactLayer::products(&mut layers, &weights, &point),
            expected
        );
        let s = F128::new(91, 73);
        let field = Arc::new(PowerField::new(s).unwrap());
        let mut expected = vec![F128::ZERO; TERNARY];
        for layer in &mut wide {
            for (out, v) in expected.iter_mut().zip(layer.skip(field.clone(), s)) {
                *out += v;
            }
        }
        assert_eq!(CompactLayer::skips(&mut layers, field, s), expected);
        let challenges = (0..point.len())
            .map(|i| F128::new(17 * i as u64 + 5, 11 * i as u64 + 19))
            .collect::<Vec<_>>();
        same(
            CompactLayer::start_tails(&mut layers, &challenges[..4]),
            super::super::combine(wide.iter_mut().map(|l| l.start_tail(&challenges[..4]))),
        );
        for i in 4..point.len() {
            let later = point.get(i + 2..).unwrap_or(&[]);
            same(
                CompactLayer::fold_tails(&mut layers, &challenges[i..i + 1], later),
                super::super::combine(
                    wide.iter_mut()
                        .map(|l| l.bind_tail(&challenges[i..i + 1], later)),
                ),
            );
        }
        for (got, expected) in CompactLayer::terminals(&layers).into_iter().zip(&wide) {
            assert_eq!(got, expected.terminal());
        }
    }
    #[test]
    fn compact_reductions_equal_wide_donor_at_every_pack_boundary() {
        let plan = Arc::new(CompiledCircuit::new(&component()));
        for count in [
            1usize, 3, 16, 17, 32, 33, 64, 65, 128, 129, 256, 257, 512, 513,
        ] {
            let words = (0..count)
                .map(|i| vec![F64((i as u64 + 3).wrapping_mul(0xd1342543de82ef95))])
                .collect::<Vec<_>>();
            let inputs = words.iter().map(Vec::as_slice).collect::<Vec<_>>();
            let compact = Arc::new(CompactCircuit::generate(plan.clone(), &inputs));
            let wide = Arc::new(PackedCircuit::generate(plan.clone(), &inputs));
            assert_eq!(compact.written(), count.div_ceil(16));
            assert_eq!(
                compact.bytes(),
                count.div_ceil(16)
                    * 2
                    * (compact.input_bits
                        + (0..2).map(|i| compact.layout(i).pool_width).sum::<usize>())
            );
            for extra in [0, 3] {
                let vars = (count.next_power_of_two().ilog2() as usize).max(9) + extra;
                let point = (0..vars - 4)
                    .map(|i| F128::new(i as u64 + 7, 3 * i as u64 + 11))
                    .collect::<Vec<_>>();
                for index in 0..2 {
                    let mut a = CompactLayer::new(
                        compact.clone(),
                        index,
                        Rc::new(RefCell::new(Scratch::new(
                            compact.max_pool_width(),
                            compact.written().div_ceil(16),
                        ))),
                    );
                    let mut b = NativeQuadraticLayer::new(
                        wide.clone(),
                        index,
                        Rc::new(RefCell::new(Scratch::new(
                            wide.max_pool_width(),
                            2 * wide.written(),
                        ))),
                    );
                    let weights = (0..compact.layout(index).gates)
                        .map(|i| F128::new(13 * i as u64 + 3, 7 * i as u64 + 1))
                        .collect::<Vec<_>>();
                    assert_eq!(
                        a.product(&weights, &point),
                        b.product(&weights, &point),
                        "product count{count} layer{index}"
                    );
                    let s = F128::new(91, 73);
                    let field = Arc::new(PowerField::new(s).unwrap());
                    assert_eq!(
                        a.skip(field.clone(), s),
                        b.skip(field, s),
                        "skip count{count} layer{index}"
                    );
                    let challenges = (0..point.len())
                        .map(|i| F128::new(17 * i as u64 + 5, 11 * i as u64 + 19))
                        .collect::<Vec<_>>();
                    same(
                        a.start_tail(&challenges[..4]),
                        b.start_tail(&challenges[..4]),
                    );
                    for i in 4..point.len() {
                        let later = point.get(i + 2..).unwrap_or(&[]);
                        same(
                            a.bind_tail(&challenges[i..i + 1], later),
                            b.bind_tail(&challenges[i..i + 1], later),
                        );
                    }
                    assert_eq!(
                        a.terminal(),
                        b.terminal(),
                        "terminal count{count} layer{index}"
                    );
                }
            }
        }
    }
}
