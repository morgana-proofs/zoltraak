// SPDX-License-Identifier: MIT OR Apache-2.0
//! LeanVM experimental prover.rs: products, bit-level skip, and fused table passes.
//! The operand view and summand are generalized from Keccak chi to independent A, B, C operands.
use super::dispatch::Dispatch;
use super::kernels::{GROUP, SkipKernel, embed, mixed_points, products, slot};
use super::operands::OperandLayout;
use super::witness::PackedCircuit;
use super::{MIXED, PACKS, PAYLOAD_BITS, SKIP, TERNARY, eq_prefix, words};
use super::{QuadraticLayerProver, TailMessage};
use donor::__generic::{Element, PolyEval, PowerField, add_mul, get, set};
use primitives::field::{F128, F128Unreduced};
use primitives::multilinear::{eq_table, interp, poly_eval};
use std::{cell::RefCell, mem::MaybeUninit, rc::Rc, sync::Arc};
mod tiles;
/// The pattern index of a binary assignment.
pub(crate) fn ternary(b: usize) -> usize {
    (0..SKIP).fold(0, |acc, k| acc + (b >> k & 1) * 3usize.pow(k as u32))
}

/// Digits a weight splits into, and the values of one.
const DIGIT_BITS: usize = 8;
const DIGITS: usize = 128 / DIGIT_BITS;
// `add_rows` sums a digit's buckets into its two nibbles.
const _: () = assert!(DIGIT_BITS == 8);
/// The packs of a part of a block position, and the words of their products: with AVX2 the whole
/// position, three registers with AVX-512 and six without; elsewhere a quarter, a block's worth of
/// which stays in cache.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
const PART: usize = PACKS;
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
const PART: usize = 8;
const PART_WORDS: usize = 48 * PART / 64;
// `pack` reads four products to three words and `add` XORs whole vectors, so `PART` divides by four
// and `PART_WORDS` by each arm's lane count. A `PART` that broke either would drop products or store
// past the array rather than fail to build.
const _: () = assert!(PART.is_multiple_of(4));
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
const _: () = assert!(PART_WORDS.is_multiple_of(8));
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    not(target_feature = "avx512f")
))]
const _: () = assert!(PART_WORDS.is_multiple_of(4));
#[cfg(target_arch = "aarch64")]
const _: () = assert!(PART_WORDS.is_multiple_of(2));

/// The products of a part of a block position's packs, 48 bits each, grouped while every digit
/// of the weights groups the block's positions.
#[derive(Clone, Copy)]
#[cfg_attr(
    all(target_arch = "x86_64", target_feature = "avx512f"),
    repr(C, align(64))
)]
#[cfg_attr(
    not(all(target_arch = "x86_64", target_feature = "avx512f")),
    repr(C, align(16))
)]
struct Part([u64; PART_WORDS]);

impl Part {
    const ZERO: Self = Self([0; PART_WORDS]);

    /// Product `q` at bits `48 * q ..`: four products to three words.
    #[inline(always)]
    fn pack(products: &[u64; PART]) -> Self {
        let mut out = [0u64; PART_WORDS];
        for (out, p) in out
            .as_chunks_mut::<3>()
            .0
            .iter_mut()
            .zip(products.as_chunks::<4>().0)
        {
            *out = [
                p[0] | p[1] << 48,
                p[1] >> 16 | p[2] << 32,
                p[2] >> 32 | p[3] << 16,
            ];
        }
        Self(out)
    }

    #[inline(always)]
    fn add(&mut self, other: &Self) {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        // SAFETY: both parts are three registers, aligned to 64, and AVX-512 is enabled at compile time.
        unsafe {
            use core::arch::x86_64::*;
            let (dst, src) = (
                self.0.as_mut_ptr().cast::<__m512i>(),
                other.0.as_ptr().cast::<__m512i>(),
            );
            for i in 0..PART_WORDS / 8 {
                let x = _mm512_xor_si512(
                    _mm512_load_si512(dst.add(i).cast()),
                    _mm512_load_si512(src.add(i).cast()),
                );
                _mm512_store_si512(dst.add(i).cast(), x);
            }
        }
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx2",
            not(target_feature = "avx512f")
        ))]
        // SAFETY: both parts are six registers, and AVX2 is enabled at compile time.
        unsafe {
            use core::arch::x86_64::*;
            let (dst, src) = (self.0.as_mut_ptr(), other.0.as_ptr());
            for i in (0..PART_WORDS).step_by(4) {
                let (d, s) = (dst.add(i).cast::<__m256i>(), src.add(i).cast::<__m256i>());
                _mm256_storeu_si256(
                    d,
                    _mm256_xor_si256(_mm256_loadu_si256(d), _mm256_loadu_si256(s)),
                );
            }
        }
        // Left to itself, the compiler XORs the words in general registers.
        #[cfg(target_arch = "aarch64")]
        // SAFETY: both parts are six words, and aarch64 always has NEON.
        unsafe {
            use core::arch::aarch64::*;
            let (dst, src) = (self.0.as_mut_ptr(), other.0.as_ptr());
            for i in (0..PART_WORDS).step_by(2) {
                vst1q_u64(
                    dst.add(i),
                    veorq_u64(vld1q_u64(dst.add(i)), vld1q_u64(src.add(i))),
                );
            }
        }
        #[cfg(not(any(
            all(target_arch = "x86_64", target_feature = "avx2"),
            target_arch = "aarch64"
        )))]
        for (x, y) in self.0.iter_mut().zip(&other.0) {
            *x ^= y;
        }
    }
}

/// Digit `d` of a weight.
#[inline(always)]
fn digit(weight: F128, d: usize) -> usize {
    let w = weight.to_limbs();
    (w[d / 8] >> (DIGIT_BITS * (d % 8))) as usize & ((1 << DIGIT_BITS) - 1)
}

/// The positions grouped by each digit of their weight: those whose digit `d` is `v` are
/// `order[d][starts[d][v]..starts[d][v + 1]]`.
struct Groups {
    order: Vec<Vec<usize>>,
    starts: Vec<[usize; (1 << DIGIT_BITS) + 1]>,
}

impl Groups {
    fn new(weights: &[F128]) -> Self {
        let mut order = vec![vec![0usize; weights.len()]; DIGITS];
        let mut starts = vec![[0usize; (1 << DIGIT_BITS) + 1]; DIGITS];
        for (d, (order, starts)) in order.iter_mut().zip(&mut starts).enumerate() {
            let digits: Vec<usize> = weights.iter().map(|&w| digit(w, d)).collect();
            for &v in &digits {
                starts[v + 1] += 1;
            }
            for v in 0..1 << DIGIT_BITS {
                starts[v + 1] += starts[v];
            }
            let mut next = *starts;
            for (p, &v) in digits.iter().enumerate() {
                order[next[v]] = p;
                next[v] += 1;
            }
        }
        Self { order, starts }
    }

    /// `sum over positions of weight[j] (x) payloads[j]` into `rows`: row `DIGIT_BITS * d + i`
    /// sums the payloads whose weight has that bit set. Each group is summed in registers, so
    /// the payloads are only read, then added into the sums of its value's low nibble and of its
    /// high one, the latter kept in registers; those make the rows of the digit's low bits and of
    /// its high bits.
    fn add_rows(&self, payloads: &[Part], rows: &mut [Part; 128]) {
        for (rows, (order, starts)) in rows
            .as_chunks_mut::<DIGIT_BITS>()
            .0
            .iter_mut()
            .zip(self.order.iter().zip(&self.starts))
        {
            let mut low = [Part::ZERO; 16];
            let mut high: [Part; 16] = std::array::from_fn(|h| {
                let mut nibble = Part::ZERO;
                for (l, low) in low.iter_mut().enumerate() {
                    let v = 16 * h + l;
                    let mut acc = Part::ZERO;
                    for &p in &order[starts[v]..starts[v + 1]] {
                        // SAFETY: `order` holds positions.
                        acc.add(unsafe { payloads.get_unchecked(p) });
                    }
                    nibble.add(&acc);
                    low.add(&acc);
                }
                nibble
            });
            for (sums, rows) in [&mut low, &mut high]
                .into_iter()
                .zip(rows.as_chunks_mut::<4>().0)
            {
                // Bit `i` of the nibble: the sums whose value has it, then fold it away.
                for (i, row) in rows.iter_mut().enumerate().rev() {
                    let (low, high) = sums[..2 << i].split_at_mut(1 << i);
                    let mut acc = Part::ZERO;
                    for (low, high) in low.iter_mut().zip(&*high) {
                        acc.add(high);
                        low.add(high);
                    }
                    *row = acc;
                }
            }
        }
    }
}

/// The sums a pass accumulates over quads of rows, unreduced ([`Round::add`]).
#[derive(Clone, Copy, Default)]
struct Sums([[u64; 6]; 8]);

impl Sums {
    fn merge(mut self, other: Self) -> Self {
        for (x, y) in self
            .0
            .as_flattened_mut()
            .iter_mut()
            .zip(other.0.as_flattened())
        {
            *x ^= y;
        }
        self
    }
}

/// The round after a pass's next one, summed over the quads of rows `R0..R3` its pairs fold from, before the next
/// round's challenge is known: `F(R0)`, `F(R1)`, `Q(R0 + R1)`, `Q(R0 + R2)`, `Q(R1 + R3)` and
/// `Q(R0 + R1 + R2 + R3)`, with `F` a row's value at `0` and `Q` the quadratic part of `F`, the value at infinity
/// of a pair whose rows sum to its argument.
#[derive(Clone, Copy)]
pub struct Quad(pub [F128; 6]);

impl Quad {
    /// The round's values at `0` and at infinity once the round before it binds `r`.
    ///
    /// Its pairs are `A = R0 + r (R0 + R1)` and `B = R2 + r (R2 + R3)`. `F` is quadratic, so
    /// `F(X + r Y) = F(X) + r (F(X + Y) + F(X) + Q(Y)) + r^2 Q(Y)`, and likewise `Q` with `Q` for `F`: `F(A)` is
    /// that at `X = R0`, `Y = R0 + R1`, and `Q(A + B)` at `X = R0 + R2`, `Y = R0 + R1 + R2 + R3`.
    pub fn at(&self, r: F128) -> (F128, F128) {
        let [f0, f1, q01, q02, q13, q0123] = self.0;
        let r2 = r.square();
        (
            f0 + r * (f0 + f1 + q01) + r2 * q01,
            q02 + r * (q02 + q13 + q0123) + r2 * q0123,
        )
    }
}

/// Once only one row remains, every further instance coordinate is zero
/// extension. Keep the row unchanged and update its common scale in F128.
struct SingleRow {
    quadratic: F128,
    linear: F128,
    scale: F128,
    // Products of the last k equality factors, indexed by k. No inversions:
    // old claim coordinates equal to one are valid zero-extension weights.
    equality: Vec<F128>,
}
impl SingleRow {
    fn message(&self, m: usize) -> TailMessage {
        let q = self.scale.square() * self.quadratic;
        let f = q + self.scale * self.linear;
        let bits = m.ilog2() as usize;
        if bits == 0 {
            return TailMessage {
                values: (f, F128::ZERO),
                quad: None,
            };
        }
        let eq = self.equality[bits - 1];
        let quad = (bits >= 2).then(|| {
            let eq = self.equality[bits - 2];
            let (f, q) = (eq * f, eq * q);
            Quad([f, F128::ZERO, q, q, F128::ZERO, q])
        });
        TailMessage {
            values: (eq * f, eq * q),
            quad,
        }
    }
}

/// The donor's round data, with A, B, C planes consecutive in each row.
/// The quadratic gate domain has `width` entries; the independent table planes have three times that.
struct Round {
    field: Arc<PowerField>,
    bits: usize,
    layout: Arc<OperandLayout>,
    eval: PolyEval,
    weights: Vec<u64>,
    constant: Vec<u64>,
    linear: Vec<(usize, Element)>,
    tiles: std::sync::OnceLock<Vec<tiles::GateTile>>,
}

impl Round {
    /// `polys` are the claim's weights in the power basis.
    fn new(
        field: Arc<PowerField>,
        weights: &[F128],
        polys: &[Element],
        s: F128,
        layout: Arc<OperandLayout>,
    ) -> Self {
        let _span = tracing::info_span!("Field round preparation").entered();
        let width = layout.gates;
        let bits = layout.pool_width;
        let mut words = vec![0u64; 2 * width];
        for (j, p) in polys.iter().take(width).enumerate() {
            set(&mut words, width, j, p);
        }
        let kappa: F128 = donor::__generic::mu_at(s).iter().sum();
        let mut coefficients = vec![F128::ZERO; bits];
        for (j, &w) in weights[..width].iter().enumerate() {
            let c = layout.views[2][j];
            if c.source != 1 {
                coefficients[c.source] += kappa * w;
            }
            if c.constant {
                coefficients[0] += kappa * w;
            }
        }
        // Absorb a linear term into an existing B factor whenever its source is present.
        // This is the donor's linear-term reindexing, for an arbitrary public operand map.
        let mut constant = vec![0u64; 2 * width];
        for (j, b) in layout.views[1].iter().take(width).enumerate() {
            let source = if b.source == 1 && b.constant {
                0
            } else {
                b.source
            };
            let c = coefficients[source];
            coefficients[source] = F128::ZERO;
            if b.constant && b.source != 1 {
                coefficients[0] += c;
            }
            set(&mut constant, width, j, &field.to_poly(c));
        }
        let linear = coefficients
            .into_iter()
            .enumerate()
            .filter(|&(_, c)| c != F128::ZERO)
            .map(|(j, c)| (j, field.to_poly(c)))
            .collect();
        Self {
            weights: field.split_row(&words, width),
            constant,
            linear,
            tiles: std::sync::OnceLock::new(),
            bits,
            layout,
            field,
            eval: PolyEval::new(s, 48),
        }
    }
    fn row_words(&self) -> usize {
        2 * self.bits
    }

    /// Add a quad of rows at weight `eq`, using the donor's unchanged fused two-round kernel.
    fn add(&self, sums: &mut Sums, rows: [&[u64]; 4], eq: F128) {
        let terms = self.field.__quad_sums_views(
            &self.weights,
            &self.constant,
            rows,
            self.bits,
            self.layout.gates,
            &self.layout.runs,
            &self.linear,
        );
        let weight = self.field.to_poly(eq);
        for (sum, term) in sums.0.iter_mut().zip(&terms) {
            add_mul(sum, term, &weight);
        }
    }

    fn single(
        &self,
        m: usize,
        dst: &mut [MaybeUninit<u64>],
        zero: &[u64],
        point: &[F128],
        dispatch: Dispatch,
        write: impl FnOnce(&mut [u64]),
    ) -> (TailMessage, SingleRow) {
        let mut row = vec![0; self.row_words()];
        write(&mut row);
        // Reuse the donor's quad kernel once to extract F(row) and Q(row).
        let terms = self.row_sums([&row, zero, zero, zero], dispatch);
        primitives::stream::Stream::new().copy(&mut dst[..row.len()], &row);
        self.single_terms(m, point, terms)
    }

    fn single_terms(
        &self,
        m: usize,
        point: &[F128],
        terms: [[u64; 4]; 8],
    ) -> (TailMessage, SingleRow) {
        let evaluate = |term: [u64; 4]| self.eval.eval(&[term[0], term[1], term[2], term[3], 0, 0]);
        let quadratic = evaluate(terms[1]);
        let linear = evaluate(terms[0]) + quadratic;
        let mut equality = Vec::with_capacity(point.len() + 1);
        equality.push(F128::ONE);
        for &r in point.iter().rev() {
            equality.push(*equality.last().unwrap() * (F128::ONE + r));
        }
        let single = SingleRow {
            quadratic,
            linear,
            scale: F128::ONE,
            equality,
        };
        (single.message(m), single)
    }

    /// One pass over the table: write the rows laid out as `to` into `dst`, `write(scratch, rows, segment, r)`
    /// giving a segment's rows from `r` on, and sum over them, while they are in cache, the round that binds
    /// their first variable, `point` the claim's coordinates after it.
    ///
    /// Where a segment holds quads of rows, a quad's weight is `eq` at the coordinates after the first, which
    /// splits it between the quad's two pairs. Its sums then give the round after's values too ([`Quad`]), so the
    /// next pass binds both variables and reads the rows once. Elsewhere a pair is summed as the quad of its rows
    /// twice, and so is the last row, whose sums nothing reads.
    #[allow(clippy::too_many_arguments)] // Donor pass inputs plus the caller's dispatch policy.
    fn pass<S: Send>(
        &self,
        to: Rows,
        dst: &mut [MaybeUninit<u64>],
        pads: &[u64],
        point: &[F128],
        dispatch: Dispatch,
        scratch: impl Fn() -> S + Sync,
        write: impl Fn(&mut S, &mut [u64], usize, usize) + Sync,
    ) -> ((F128, F128), Option<Quad>) {
        let row_words = self.row_words();
        let group = to.m.min(4);
        let next = point.first().copied();
        // A task per group of rows written, the last of a segment filled with its padding row.
        let (tasks, groups) = (to.live.div_ceil(group), to.m / group);
        let point = if group == 4 { &point[1..] } else { point };
        let (local, segment) = point.split_at(groups.ilog2() as usize);
        let eq = eq_prefix(local, tasks);
        let segments = eq_prefix(segment, to.segments);
        let ptr = parallel::SendPtr(dst[..to.len() * row_words].as_mut_ptr());
        let sums = dispatch.reduce(
            to.segments * tasks,
            || (scratch(), vec![0u64; group * row_words]),
            Sums::default,
            |(scratch, rows), sums, task| {
                let (segment, t) = (task / tasks, task % tasks);
                let n = (to.live - group * t).min(group);
                write(scratch, &mut rows[..n * row_words], segment, group * t);
                let row = |k: usize| {
                    if k % group < n {
                        &rows[k % group * row_words..][..row_words]
                    } else {
                        &pads[segment * row_words..][..row_words]
                    }
                };
                self.add(sums, std::array::from_fn(row), eq[t] * segments[segment]);
                // SAFETY: each task owns its rows of `dst`, among the `to.len()` it holds.
                let out = unsafe {
                    ptr.slice((to.live * segment + group * t) * row_words, n * row_words)
                };
                // Built in cache for the round values, then published: the next round reads them.
                primitives::stream::Stream::new().copy(out, &rows[..n * row_words]);
            },
            Sums::merge,
        );
        // Scratch padding is zero. Entirely padded groups contribute zero;
        // their equality weights are already included in the live prefix.
        self.finish_sums(sums, group, next)
    }

    fn finish_sums(
        &self,
        sums: Sums,
        group: usize,
        next: Option<F128>,
    ) -> ((F128, F128), Option<Quad>) {
        let [f0, q01, f2, q23, f1, q02, q13, q0123] = sums.0.map(|sum| self.eval.eval(&sum));
        if group < 4 {
            return ((f0, q01), None);
        }
        (
            (
                interp(f0, f2, next.unwrap()),
                interp(q01, q23, next.unwrap()),
            ),
            Some(Quad([f0, f1, q01, q02, q13, q0123])),
        )
    }

    /// Bind one or two variables, at `challenges`, on the rows of `src`, laid out as `from`, into `dst`, and
    /// sum over what was written ([`Self::pass`]). Rows are in the order their variables bind them, so a row
    /// written is the two or four it folds from, weighted by `eq` of the challenges.
    #[allow(clippy::too_many_arguments)] // Preserve separate source, destination and padding slices.
    fn fold(
        &self,
        src: &[MaybeUninit<u64>],
        from: Rows,
        dst: &mut [MaybeUninit<u64>],
        pads: &[u64],
        challenges: &[F128],
        point: &[F128],
        dispatch: Dispatch,
    ) -> (TailMessage, Option<SingleRow>) {
        let row_words = self.row_words();
        let to = challenges.iter().fold(from, |layout, _| layout.next());
        if self.tile_rows(to, dispatch) {
            return self.fold_tiled(src, from, dst, pads, challenges, point, dispatch);
        }
        let eq: Vec<Element> = eq_table(challenges)
            .iter()
            .map(|&e| self.field.to_poly(e))
            .collect();
        let write = |_: &mut (), rows: &mut [u64], segment: usize, r: usize| {
            for (v, out) in (to.m * segment + r..).zip(rows.chunks_exact_mut(row_words)) {
                let row = |b: usize| {
                    let u = eq.len() * v + b;
                    // SAFETY: `src` is the table the pass before laid out as `from`, and the rows `to` folds from
                    // are among its segments.
                    unsafe { from.row(src, pads, u / from.m, u % from.m, row_words) }
                };
                let other = |b: usize| (row(b + 1), &eq[b + 1]);
                match eq.len() {
                    2 => self.field.fold_row(out, row(0), [other(0)], self.bits),
                    _ => {
                        self.field
                            .fold_row(out, row(0), [other(0), other(1), other(2)], self.bits)
                    }
                }
            }
        };
        if to.live == 1 && to.segments == 1 {
            let (message, single) = self.single(to.m, dst, pads, point, dispatch, |row| {
                write(&mut (), row, 0, 0)
            });
            (message, Some(single))
        } else {
            let (values, quad) = self.pass(to, dst, pads, point, dispatch, || (), write);
            (TailMessage { values, quad }, None)
        }
    }
}

/// The rows of the table the tail folds: per segment, the first `live` of `m`, then, if there are
/// fewer, the padding row every later one equals, kept apart. Once a segment is down to one row, the segments'
/// rows are those of one segment.
#[derive(Clone, Copy)]
struct Rows {
    m: usize,
    live: usize,
    segments: usize,
}

impl Rows {
    fn len(&self) -> usize {
        self.segments * self.live
    }

    /// The layout once the next variable is bound: the group, the block's, then the segment's.
    fn next(&self) -> Self {
        match self.m {
            // The fold writes every segment's row, a padding one included.
            2 => Self {
                m: self.segments,
                live: self.segments,
                segments: 1,
            },
            m => Self {
                m: m / 2,
                live: self.live.div_ceil(2),
                ..*self
            },
        }
    }

    /// Row `r` of `segment`.
    ///
    /// # Safety
    ///
    /// `segment` is one of the layout's, and `table` was written by a pass laid out as `self`.
    unsafe fn row<'t>(
        &self,
        table: &'t [MaybeUninit<u64>],
        pads: &'t [u64],
        segment: usize,
        r: usize,
        row_words: usize,
    ) -> &'t [u64] {
        if r < self.live {
            let row = &table[(self.live * segment + r) * row_words..][..row_words];
            // SAFETY: such a pass writes the first `live` rows of every segment, by the caller's contract.
            unsafe { row.assume_init_ref() }
        } else {
            &pads[segment * row_words..][..row_words]
        }
    }
}

pub struct Scratch {
    table: Vec<MaybeUninit<u64>>,
    padding: Vec<u64>,
    source_words: usize,
}
impl Scratch {
    pub fn new(width: usize, rows: usize) -> Self {
        let source_words = rows.max(1) * 2 * width;
        Self {
            table: primitives::uninit_vec(source_words + rows.div_ceil(2).max(1) * 2 * width),
            padding: vec![0; 2 * width],
            source_words,
        }
    }
}

pub struct NativeQuadraticLayer {
    source: Arc<PackedCircuit>,
    index: usize,
    scratch: Rc<RefCell<Scratch>>,
    weights: Vec<F128>,
    point: Vec<F128>,
    per_pack: Vec<[F128; 47]>,
    polys: Vec<Element>,
    field: Option<Arc<PowerField>>,
    s: F128,
    tail: Option<Tail>,
}
impl NativeQuadraticLayer {
    pub fn new(source: Arc<PackedCircuit>, index: usize, scratch: Rc<RefCell<Scratch>>) -> Self {
        Self {
            source,
            index,
            scratch,
            weights: Vec::new(),
            point: Vec::new(),
            per_pack: Vec::new(),
            polys: Vec::new(),
            field: None,
            s: F128::ZERO,
            tail: None,
        }
    }
    fn width(&self) -> usize {
        self.source.widths[self.index]
    }
    fn pack_products(&self) -> Vec<[F128; 47]> {
        cfg_select! {
            all(target_arch="x86_64",target_feature="avx2",target_feature="gfni") => {self.pack_products_gfni()}
            _ => {self.pack_products_buckets()}
        }
    }

    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "gfni"
    ))]
    fn pack_products_gfni(&self) -> Vec<[F128; 47]> {
        let weights = eq_prefix(&self.point[SKIP + 1..], self.source.written());
        let source = &self.source;
        let index = self.index;
        let kernel = super::products_gfni::ProductSums::new(&self.weights, source.layout(index));
        let blocks = source.written();
        let sums = if blocks != 0 && blocks < parallel::num_threads() {
            let cached = (0..blocks)
                .map(|g| source.pool(index, g))
                .collect::<Vec<_>>();
            let pools = cached.iter().map(|b| b.as_ref()).collect::<Vec<_>>();
            let staged =
                kernel.partitioned_blocks(&pools, parallel::num_threads().div_ceil(blocks));
            let mut sums = vec![F128Unreduced::ZERO; PAYLOAD_BITS];
            parallel::chunks_mut(&mut sums, 128, |task, sums| {
                for (g, scratch) in staged.iter().enumerate() {
                    for (sum, v) in sums.iter_mut().zip(&scratch.out[128 * task..]) {
                        *sum ^= weights[g].mul_unreduced(F128::from_limbs(*v));
                    }
                }
            });
            sums
        } else {
            parallel::map_reduce_with_state(
                self.source.written(),
                || kernel.scratch(),
                || vec![F128Unreduced::ZERO; PAYLOAD_BITS],
                |scratch, sums, g| {
                    kernel.block_sums(scratch, &source.pool(index, g));
                    for (sum, v) in sums.iter_mut().zip(scratch.out.iter()) {
                        *sum ^= weights[g].mul_unreduced(F128::from_limbs(*v));
                    }
                },
                |mut a, b| {
                    for (x, y) in a.iter_mut().zip(b) {
                        *x ^= y;
                    }
                    a
                },
            )
        };
        super::products_gfni::coefficients(&sums.iter().map(|s| s.reduce()).collect::<Vec<_>>())
    }

    #[cfg_attr(
        all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "gfni"
        ),
        allow(dead_code)
    )]
    fn pack_products_buckets(&self) -> Vec<[F128; 47]> {
        let weights = eq_prefix(&self.point[SKIP + 1..], self.source.written());
        let source = &self.source;
        let index = self.index;
        let layout = source.layout(index);
        let width = self.width();
        let groups = Groups::new(&self.weights);
        let sums = parallel::map_reduce_with_state(
            self.source.written(),
            || {
                (
                    vec![vec![Part::ZERO; width]; PACKS / PART],
                    vec![[Part::ZERO; 128]; PACKS / PART],
                    vec![
                        [0u32; PACKS];
                        8 * (1 + layout
                            .product_batches
                            .iter()
                            .map(|b| b.inputs.len())
                            .max()
                            .unwrap_or(0))
                    ],
                )
            },
            || vec![F128Unreduced::ZERO; PAYLOAD_BITS],
            |(payloads, rows, embeddings), sums, g| {
                let pool = source.pool(index, g);
                for (j, out) in embeddings[..8].iter_mut().enumerate() {
                    *out = embed(words(&pool, j));
                }
                for batch in &layout.product_batches {
                    for (local, &group) in batch.inputs.iter().enumerate() {
                        for k in 0..8 {
                            embeddings[8 * (1 + local) + k] = embed(words(&pool, 8 * group + k));
                        }
                    }
                    for column in &batch.columns {
                        for k in 0..8 {
                            let j = 8 * column.output + k;
                            let operands: [[u32; PACKS]; 3] = std::array::from_fn(|side| {
                                let x = embeddings[column.sources[side][k]];
                                if column.constants[side][k] {
                                    std::array::from_fn(|q| x[q] ^ embeddings[0][q])
                                } else {
                                    x
                                }
                            });
                            let p = products(&operands[0], &operands[1], &operands[2]);
                            for (q, part) in payloads.iter_mut().enumerate() {
                                part[j] = Part::pack(p[PART * q..][..PART].try_into().unwrap());
                            }
                        }
                    }
                }
                for (payloads, rows) in payloads.iter().zip(rows.iter_mut()) {
                    groups.add_rows(payloads, rows);
                }
                let mut columns = [[0u64; 64]; 2];
                for m in 0..PAYLOAD_BITS / 64 {
                    let (q, w) = (m / PART_WORDS, m % PART_WORDS);
                    for (k, column) in columns.iter_mut().enumerate() {
                        for (b, word) in column.iter_mut().enumerate() {
                            *word = rows[q][64 * k + b].0[w];
                        }
                        super::transpose64(column);
                    }
                    for (t, sum) in sums[64 * m..][..64].iter_mut().enumerate() {
                        *sum ^= weights[g].mul_unreduced(F128::new(columns[0][t], columns[1][t]));
                    }
                }
            },
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    *x ^= y;
                }
                a
            },
        );
        (0..PACKS)
            .map(|q| std::array::from_fn(|c| sums[48 * q + c].reduce()))
            .collect()
    }
}

impl QuadraticLayerProver for NativeQuadraticLayer {
    fn local_kernel(&self) -> bool {
        true
    }
    fn product(&mut self, weights: &[F128], point: &[F128]) -> [F128; 47] {
        self.weights = weights.to_vec();
        self.weights.resize(self.width(), F128::ZERO);
        self.point = point.to_vec();
        self.per_pack = tracing::info_span!("Product").in_scope(|| self.pack_products());
        let weights = eq_table(&point[..SKIP + 1]);
        std::array::from_fn(|c| (0..PACKS).map(|q| weights[q] * self.per_pack[q][c]).sum())
    }
    fn skip(&mut self, field: Arc<PowerField>, s: F128) -> Vec<F128> {
        let _span = tracing::info_span!("Skip").entered();
        self.polys = self.weights.iter().map(|&w| field.to_poly(w)).collect();
        let groups = eq_prefix(&self.point[SKIP..], 2 * self.source.written())
            .iter()
            .map(|&e| field.to_poly(e))
            .collect::<Vec<_>>();
        let source = &self.source;
        let index = self.index;
        let operand_layout = source.layout(index);
        let polys = &self.polys;
        let kernel = SkipKernel::new(polys, &operand_layout, source.needs_mask());
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "gfni"
        ))]
        let partitions = if source.written() != 0 {
            parallel::num_threads()
                .div_ceil(source.written())
                .min(kernel.work_items().max(1))
        } else {
            1
        };
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "gfni"
        ))]
        let staged = (partitions > 1).then(|| {
            let blocks = (0..source.written())
                .map(|g| source.pool(index, g))
                .collect::<Vec<_>>();
            let pools = blocks.iter().map(|b| b.as_ref()).collect::<Vec<_>>();
            kernel.partitioned_blocks(&pools, partitions)
        });
        let mixed = parallel::map_reduce_with_state(
            source.written(),
            || None,
            || vec![[0u64; 5]; MIXED],
            |scratch, total, g| {
                #[cfg(all(
                    target_arch = "x86_64",
                    target_feature = "avx2",
                    target_feature = "gfni"
                ))]
                let skip = if let Some(staged) = &staged {
                    staged[g].as_ref()
                } else {
                    let skip = scratch.get_or_insert_with(|| kernel.scratch());
                    skip.run(&source.pool(index, g), &operand_layout);
                    &**skip
                };
                #[cfg(not(all(
                    target_arch = "x86_64",
                    target_feature = "avx2",
                    target_feature = "gfni"
                )))]
                let skip = {
                    let skip = scratch.get_or_insert_with(|| kernel.scratch());
                    skip.run(&source.pool(index, g), &operand_layout);
                    &**skip
                };
                for half in 0..2 {
                    for (i, total) in total.iter_mut().enumerate() {
                        add_mul(total, &skip.get(slot(half, i)), &groups[2 * g + half]);
                    }
                }
            },
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    for (x, y) in x.iter_mut().zip(y) {
                        *x ^= y;
                    }
                }
                a
            },
        );
        let eval = tracing::info_span!("Skip polynomial tables").in_scope(|| PolyEval::new(s, 40));
        let mut sums = vec![F128::ZERO; TERNARY];
        for (slot, p) in mixed_points().into_iter().enumerate() {
            sums[p] = eval.eval(&mixed[slot]);
        }
        let half = self.point[SKIP];
        for q in 0..GROUP {
            sums[ternary(q)] = (F128::ONE + half) * poly_eval(&self.per_pack[q], s)
                + half * poly_eval(&self.per_pack[GROUP + q], s);
        }
        self.field = Some(field);
        self.s = s;
        sums
    }
    fn start_tail(&mut self, challenges: &[F128]) -> TailMessage {
        let field = self.field.take().unwrap();
        let round = Round::new(
            field,
            &self.weights,
            &self.polys,
            self.s,
            self.source.layout(self.index),
        );
        let layout = Rows {
            m: 2usize << (self.point.len() - 5),
            live: 2 * self.source.written(),
            segments: 1,
        };
        let mut tail = Tail {
            state: TailState {
                round,
                layout,
                current: 0,
                single: None,
            },
            scratch: self.scratch.clone(),
        };
        let message = tracing::info_span!("Tables").in_scope(|| {
            tail.fill(
                &self.source,
                self.index,
                challenges,
                &self.point[SKIP + 1..],
            )
        });
        self.tail = Some(tail);
        message
    }
    fn bind_tail(&mut self, challenges: &[F128], later: &[F128]) -> TailMessage {
        tracing::info_span!("Tail").in_scope(|| self.tail.as_mut().unwrap().fold(challenges, later))
    }
    fn terminal(&self) -> [Vec<F128>; 3] {
        self.tail.as_ref().unwrap().terminal()
    }
}

pub(super) struct TailState {
    round: Round,
    layout: Rows,
    current: usize,
    single: Option<SingleRow>,
}
impl TailState {
    pub(super) fn is_single(&self) -> bool {
        self.single.is_some()
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) fn from_rows(
        field: Arc<PowerField>,
        weights: &[F128],
        s: F128,
        operands: Arc<OperandLayout>,
        m: usize,
        live: usize,
        scratch: &mut Scratch,
        point: &[F128],
        dispatch: Dispatch,
        write: impl Fn(&mut [u64], usize) + Sync,
    ) -> (Self, TailMessage) {
        let polys = weights
            .iter()
            .map(|&w| field.to_poly(w))
            .collect::<Vec<_>>();
        let round = Round::new(field, weights, &polys, s, operands);
        let layout = Rows {
            m,
            live,
            segments: 1,
        };
        let (message, single) = {
            let Scratch { table, padding, .. } = &mut *scratch;
            if live == 1 {
                let (message, single) =
                    round.single(m, table, padding, point, dispatch, |row| write(row, 0));
                (message, Some(single))
            } else {
                let (values, quad) = round.pass(
                    layout,
                    table,
                    padding,
                    point,
                    dispatch,
                    || (),
                    |_, rows, _, r| write(rows, r),
                );
                (TailMessage { values, quad }, None)
            }
        };
        (
            Self {
                round,
                layout,
                current: 0,
                single,
            },
            message,
        )
    }
}

pub(super) struct Tail {
    state: TailState,
    scratch: Rc<RefCell<Scratch>>,
}
impl Tail {
    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    fn from_rows(
        field: Arc<PowerField>,
        weights: &[F128],
        s: F128,
        operands: Arc<OperandLayout>,
        m: usize,
        live: usize,
        scratch: Rc<RefCell<Scratch>>,
        point: &[F128],
        write: impl Fn(&mut [u64], usize) + Sync,
    ) -> (Self, TailMessage) {
        let (state, message) = TailState::from_rows(
            field,
            weights,
            s,
            operands,
            m,
            live,
            &mut scratch.borrow_mut(),
            point,
            Dispatch::Pool,
            write,
        );
        (Self { state, scratch }, message)
    }
    pub(super) fn state_mut(&mut self) -> &mut TailState {
        &mut self.state
    }
    pub(super) fn state(&self) -> &TailState {
        &self.state
    }
    pub(super) fn scratch(&self) -> Rc<RefCell<Scratch>> {
        self.scratch.clone()
    }
    pub(super) fn from_state(state: TailState, scratch: Rc<RefCell<Scratch>>) -> Self {
        Self { state, scratch }
    }
    fn fill(
        &mut self,
        source: &PackedCircuit,
        index: usize,
        challenges: &[F128],
        point: &[F128],
    ) -> TailMessage {
        let round = &self.state.round;
        let bits = round.bits;
        let row_words = round.row_words();
        let fold = eq_table(challenges)
            .iter()
            .map(|&e| round.field.to_poly(e))
            .collect::<Vec<_>>();
        let fold: [[u64; GROUP]; 2] = std::array::from_fn(|k| std::array::from_fn(|q| fold[q][k]));
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        let maps = super::table_maps::RowMaps::new(&round.field, &fold);
        let mut scratch = self.scratch.borrow_mut();
        let Scratch { table, padding, .. } = &mut *scratch;
        if round.tile_rows(self.state.layout, Dispatch::Pool) {
            // A boundary view can own a gathered pool. Prepare it once per
            // block, before several wire jobs borrow it.
            let pools = parallel::map_collect(source.written(), |g| source.pool(index, g));
            let (values, quad) = round.pass_tiled(
                self.state.layout,
                table,
                padding,
                point,
                Dispatch::Pool,
                2,
                |_input, rows, _segment, r, range| {
                    let width = range.len();
                    let block = &pools[r / 2]
                        [super::BLOCK_WORDS * range.start..super::BLOCK_WORDS * range.end];
                    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
                    maps.rows(block, rows, 2, width);
                    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
                    {
                        for j in 0..width {
                            let sums = super::kernels::fold_groups(&embed(words(block, j)), &fold);
                            for (wide, sum) in
                                _input[..6 * width].chunks_exact_mut(3 * width).zip(sums)
                            {
                                let sum: [u64; 3] = donor::__generic::carry(&sum);
                                for (k, &word) in sum.iter().enumerate() {
                                    wide[k * width + j] = word;
                                }
                            }
                        }
                        for (out, wide) in rows
                            .chunks_exact_mut(2 * width)
                            .zip(_input[..6 * width].chunks_exact(3 * width))
                        {
                            round.field.reduce_row(out, wide, width);
                        }
                    }
                },
            );
            return TailMessage { values, quad };
        }
        let build = |wide: &mut Vec<u64>, rows: &mut [u64], _: usize, r: usize| {
            for (g, rows) in rows.chunks_exact_mut(2 * row_words).enumerate() {
                let block = source.pool(index, r / 2 + g);
                #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
                {
                    let _ = &wide;
                    maps.rows(&block, rows, 2, bits);
                }
                #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
                {
                    for j in 0..bits {
                        let sums = super::kernels::fold_groups(&embed(words(&block, j)), &fold);
                        for (wide, sum) in wide.chunks_exact_mut(3 * bits).zip(sums) {
                            let sum: [u64; 3] = donor::__generic::carry(&sum);
                            for (k, &word) in sum.iter().enumerate() {
                                wide[k * bits + j] = word;
                            }
                        }
                    }
                    for (out, wide) in rows
                        .chunks_exact_mut(row_words)
                        .zip(wide.chunks_exact(3 * bits))
                    {
                        round.field.reduce_row(out, wide, bits);
                    }
                }
            }
        };
        let scratch = || {
            vec![
                0u64;
                if cfg!(all(target_arch = "x86_64", target_feature = "avx2")) {
                    0
                } else {
                    6 * bits
                }
            ]
        };
        let (values, quad) = round.pass(
            self.state.layout,
            table,
            padding,
            point,
            Dispatch::Pool,
            scratch,
            build,
        );
        TailMessage { values, quad }
    }
    pub(super) fn fold(&mut self, challenges: &[F128], point: &[F128]) -> TailMessage {
        self.state.fold(
            challenges,
            point,
            &mut self.scratch.borrow_mut(),
            Dispatch::Pool,
        )
    }
    pub(super) fn terminal(&self) -> [Vec<F128>; 3] {
        self.state.terminal(&self.scratch.borrow())
    }
}
impl TailState {
    pub(super) fn fold(
        &mut self,
        challenges: &[F128],
        point: &[F128],
        scratch: &mut Scratch,
        dispatch: Dispatch,
    ) -> TailMessage {
        if let Some(single) = &mut self.single {
            for &r in challenges {
                single.scale *= F128::ONE + r;
                self.layout = self.layout.next();
            }
            return single.message(self.layout.m);
        }
        let Scratch {
            table,
            padding,
            source_words,
        } = &mut *scratch;
        let (a, b) = table.split_at_mut(*source_words);
        let (src, dst) = if self.current == 0 { (a, b) } else { (b, a) };
        let (message, single) =
            self.round
                .fold(src, self.layout, dst, padding, challenges, point, dispatch);
        self.layout = challenges
            .iter()
            .fold(self.layout, |layout, _| layout.next());
        self.current = 1 - self.current;
        self.single = single;
        message
    }
    pub(super) fn terminal(&self, scratch: &Scratch) -> [Vec<F128>; 3] {
        let _span = tracing::info_span!("Terminal conversion").entered();
        let base = if self.current == 0 {
            0
        } else {
            scratch.source_words
        };
        // SAFETY: the last tail pass writes a full live row, including a row for an empty component.
        let row = unsafe { scratch.table[base..base + self.round.row_words()].assume_init_ref() };
        let layout = &self.round.layout;
        let scale = self
            .single
            .as_ref()
            .map_or(F128::ONE, |single| single.scale);
        let values = (0..self.round.bits)
            .map(|j| {
                let value = self.round.field.to_field(&get(row, self.round.bits, j));
                if scale == F128::ONE {
                    value
                } else {
                    value * scale
                }
            })
            .collect::<Vec<_>>();
        let mask = values[0];
        std::array::from_fn(|side| {
            layout.views[side]
                .iter()
                .map(|view| values[view.source] + if view.constant { mask } else { F128::ZERO })
                .collect()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "gfni"
    ))]
    #[test]
    fn partitioned_product_and_skip_match_whole_blocks_at_affine_boundaries() {
        use super::super::{kernels::SLOTS, products_gfni::ProductSums};
        let gates = 5 * 64;
        let outputs = (0..3 * gates)
            .map(|j| {
                if j / gates == 1 {
                    (j + 64) % gates
                } else {
                    j % gates
                }
            })
            .collect::<Vec<_>>();
        let constants = (0..3 * gates).map(|j| j < gates).collect::<Vec<_>>();
        let cycle = Arc::new(OperandLayout::new(&outputs, &constants, usize::MAX));
        let outputs = (0..3 * 65)
            .map(|j| match j / 65 {
                0 => 0,
                1 => 1 + j % 17,
                _ => 64 + j % 65,
            })
            .collect::<Vec<_>>();
        let constants = (0..3 * 65).map(|j| j % 3 == 0).collect::<Vec<_>>();
        let fanout = Arc::new(OperandLayout::new(&outputs, &constants, usize::MAX));
        let layouts = [cycle, fanout];
        assert!(!layouts[0].cycles.is_empty());
        assert!(!layouts[1].cofactors.is_empty());
        for layout in layouts {
            #[cfg(not(all(target_feature = "avx512f", target_feature = "avx512bw")))]
            {
                let mut owners = vec![usize::MAX; layout.width / 8];
                for (i, batch) in layout.product_batches.iter().enumerate() {
                    for col in &batch.columns {
                        assert_eq!(owners[col.output], usize::MAX);
                        owners[col.output] = i;
                    }
                }
                for pair in owners.as_chunks::<2>().0 {
                    assert_eq!(pair[0], pair[1]);
                }
            }
            let weights = (0..layout.width)
                .map(|j| {
                    if j % 13 == 0 {
                        F128::ZERO
                    } else {
                        F128::new((11 * j + 7) as u64, (19 * j + 3) as u64)
                    }
                })
                .collect::<Vec<_>>();
            let pools = [3usize, 512].map(|count| {
                let mut pool = vec![0u64; 8 * layout.pool_width];
                for word in 0..8 {
                    let live = count.saturating_sub(64 * word).min(64);
                    let mask = u64::MAX.checked_shr((64 - live) as u32).unwrap_or(0);
                    pool[word] = mask;
                    for position in 2..layout.pool_width {
                        pool[8 * position + word] = (position as u64 + 3)
                            .wrapping_mul(0x9e3779b97f4a7c15)
                            .rotate_left((7 * word) as u32)
                            & mask;
                    }
                }
                pool
            });
            let kernel = ProductSums::new(&weights, layout.clone());
            let expected = pools.each_ref().map(|pool| {
                let mut scratch = kernel.scratch();
                kernel.block_sums(&mut scratch, pool);
                scratch.out
            });
            for parts in [1, 2, 3, 8, 16, 31] {
                let actual =
                    kernel.partitioned_blocks(&pools.each_ref().map(|p| p.as_slice()), parts);
                for (actual, expected) in actual.iter().zip(&expected) {
                    assert_eq!(actual.out, *expected, "product partitions={parts}");
                }
            }
            let polys = weights.iter().map(|w| w.to_limbs()).collect::<Vec<_>>();
            let kernel = SkipKernel::new(&polys, &layout, true);
            for parts in [1, 2, 3, 8, 16, 31] {
                let blocks =
                    kernel.partitioned_blocks(&pools.each_ref().map(|p| p.as_slice()), parts);
                for (block, pool) in blocks.iter().zip(&pools) {
                    let mut full = kernel.scratch();
                    full.run(pool, &layout);
                    for slot in 0..SLOTS {
                        assert_eq!(
                            block.get(slot),
                            full.get(slot),
                            "merged CRT partitions={parts}"
                        );
                    }
                }
            }
            for pool in &pools {
                let mut full = kernel.scratch();
                full.run(pool, &layout);
                let expected = (0..SLOTS).map(|i| full.get(i)).collect::<Vec<_>>();
                for parts in [1, 2, 3, 8, 16, 31] {
                    let mut actual = vec![[0u64; 3]; SLOTS];
                    let mut scratch = kernel.scratch();
                    for part in 0..parts {
                        scratch.run_partition(pool, part, parts);
                        for (i, out) in actual.iter_mut().enumerate() {
                            for (out, value) in out.iter_mut().zip(scratch.get(i)) {
                                *out ^= value;
                            }
                        }
                    }
                    assert_eq!(actual, expected, "skip partitions={parts}");
                }
            }
        }
    }

    fn layout(gates: usize) -> Arc<OperandLayout> {
        let outputs = (0..3 * gates)
            .map(|i| match i / gates {
                0 if i % 5 == 0 => usize::MAX,
                0 => i % gates,
                1 => (i + 1) % gates,
                _ => gates + i % gates,
            })
            .collect::<Vec<_>>();
        let constants = (0..3 * gates).map(|i| i % 3 == 0).collect::<Vec<_>>();
        Arc::new(OperandLayout::new(&outputs, &constants, usize::MAX))
    }

    // Independent field-level oracle: no power-basis row kernel, lazy scaling,
    // or prefix equality helper. It also exercises C sources absent from A/B.
    fn parts(layout: &OperandLayout, weights: &[F128], kappa: F128, row: &[F128]) -> (F128, F128) {
        let mut q = F128::ZERO;
        let mut l = F128::ZERO;
        for (j, &w) in weights.iter().enumerate() {
            let [a, b, c] = layout.views.each_ref().map(|view| {
                let v = view[j];
                row[v.source] + if v.constant { row[0] } else { F128::ZERO }
            });
            q += w * a * b;
            l += w * kappa * c;
        }
        (q, l)
    }
    fn reference(
        layout: &OperandLayout,
        weights: &[F128],
        kappa: F128,
        rows: &[Vec<F128>],
        m: usize,
        point: &[F128],
    ) -> TailMessage {
        let zero = vec![F128::ZERO; layout.pool_width];
        let row = |i: usize| rows.get(i).unwrap_or(&zero);
        let q = |r: &[F128]| parts(layout, weights, kappa, r).0;
        let f = |r: &[F128]| {
            let (q, l) = parts(layout, weights, kappa, r);
            q + l
        };
        let add =
            |a: &[F128], b: &[F128]| a.iter().zip(b).map(|(&a, &b)| a + b).collect::<Vec<_>>();
        if m < 4 {
            return TailMessage {
                values: (
                    f(row(0)),
                    if m == 1 {
                        F128::ZERO
                    } else {
                        q(&add(row(0), row(1)))
                    },
                ),
                quad: None,
            };
        }
        let mut sums = [F128::ZERO; 8];
        for g in 0..rows.len().div_ceil(4) {
            let [a, b, c, d] = std::array::from_fn(|i| row(4 * g + i));
            let (ab, cd) = (add(a, b), add(c, d));
            let terms = [
                f(a),
                q(&ab),
                f(c),
                q(&cd),
                f(b),
                q(&add(a, c)),
                q(&add(b, d)),
                q(&add(&ab, &cd)),
            ];
            let eq = point[1..].iter().enumerate().fold(F128::ONE, |v, (i, &r)| {
                v * if g >> i & 1 != 0 { r } else { F128::ONE + r }
            });
            for (sum, term) in sums.iter_mut().zip(terms) {
                *sum += eq * term;
            }
        }
        let [f0, q01, f2, q23, f1, q02, q13, q0123] = sums;
        TailMessage {
            values: (interp(f0, f2, point[0]), interp(q01, q23, point[0])),
            quad: Some(Quad([f0, f1, q01, q02, q13, q0123])),
        }
    }
    fn same(a: TailMessage, b: TailMessage) {
        assert_eq!(a.values, b.values);
        assert_eq!(a.quad.map(|q| q.0), b.quad.map(|q| q.0));
    }
    fn saved_row(tail: &Tail) -> Vec<u64> {
        let scratch = tail.scratch.borrow();
        let start = if tail.state.current == 0 {
            0
        } else {
            scratch.source_words
        };
        // SAFETY: only called once one live row has been initialized in this buffer.
        unsafe { scratch.table[start..start + tail.state.round.row_words()].assume_init_ref() }
            .to_vec()
    }

    #[test]
    fn tiled_rows_match_fused_pass_and_dense_oracle_through_partial_and_single_rows() {
        let s = F128::new(91, 73);
        let field = Arc::new(PowerField::new(s).unwrap());
        let kappa = donor::__generic::mu_at(s).iter().sum();
        for gates in [97, 257, 513] {
            let layout = layout(gates);
            let bits = layout.pool_width;
            let weights = (0..gates)
                .map(|j| F128::new(7 * j as u64 + 3, 11 * j as u64 + 5))
                .collect::<Vec<_>>();
            let polys = weights
                .iter()
                .map(|&w| field.to_poly(w))
                .collect::<Vec<_>>();
            let round = Round::new(field.clone(), &weights, &polys, s, layout.clone());
            for live in [1, 2, 3, 5, 12] {
                let shape = Rows {
                    m: 64,
                    live,
                    segments: 1,
                };
                let point = (0..6).map(|i| F128::new(i + 7, 13)).collect::<Vec<_>>();
                let mut rows = (0..live)
                    .map(|i| {
                        (0..bits)
                            .map(|j| {
                                if j == 1 {
                                    F128::ZERO
                                } else {
                                    F128::new((i * bits + j) as u64 + 31, 17 * j as u64 + 5)
                                }
                            })
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>();
                let mut encoded = vec![0; live * 2 * bits];
                for (out, row) in encoded.chunks_exact_mut(2 * bits).zip(&rows) {
                    for (j, &v) in row.iter().enumerate() {
                        set(out, bits, j, &field.to_poly(v));
                    }
                }
                let padding = vec![0; 2 * bits];
                let mut fused = primitives::uninit_vec(encoded.len());
                let mut tiled = primitives::uninit_vec(encoded.len());
                let (values, quad) = round.pass(
                    shape,
                    &mut fused,
                    &padding,
                    &point[1..],
                    Dispatch::Inline,
                    || (),
                    |_, out, _, r| {
                        let start = r * 2 * bits;
                        out.copy_from_slice(&encoded[start..start + out.len()]);
                    },
                );
                let old = TailMessage { values, quad };
                for dispatch in [Dispatch::Inline, Dispatch::Pool] {
                    let (values, quad) = round.pass_tiled(
                        shape,
                        &mut tiled,
                        &padding,
                        &point[1..],
                        dispatch,
                        1,
                        |_, out, _, r, range| {
                            let width = range.len();
                            for limb in 0..2 {
                                out[limb * width..(limb + 1) * width].copy_from_slice(
                                    &encoded[r * 2 * bits + limb * bits + range.start
                                        ..r * 2 * bits + limb * bits + range.end],
                                );
                            }
                        },
                    );
                    same(
                        TailMessage { values, quad },
                        TailMessage {
                            values: old.values,
                            quad: old.quad,
                        },
                    );
                    // SAFETY: both complete passes wrote every live row, including both limbs.
                    assert_eq!(unsafe { tiled.assume_init_ref() }, unsafe {
                        fused.assume_init_ref()
                    });
                }
                same(
                    old,
                    reference(&layout, &weights, kappa, &rows, shape.m, &point[1..]),
                );
                let mut shape = shape;
                let mut bound = 0;
                while bound < 6 {
                    let n = (6 - bound).min(if bound % 3 == 0 { 1 } else { 2 });
                    let challenges = (bound..bound + n)
                        .map(|i| match i % 3 {
                            0 => F128::ZERO,
                            1 => F128::ONE,
                            _ => F128::new(19 * i as u64 + 3, 29),
                        })
                        .collect::<Vec<_>>();
                    let later = point.get(bound + n + 1..).unwrap_or(&[]);
                    let next = challenges.iter().fold(shape, |shape, _| shape.next());
                    let mut dst = primitives::uninit_vec(next.len() * 2 * bits);
                    let (message, single) = round.fold_tiled(
                        &tiled,
                        shape,
                        &mut dst,
                        &padding,
                        &challenges,
                        later,
                        Dispatch::Pool,
                    );
                    for &r in &challenges {
                        rows = rows
                            .chunks(2)
                            .map(|pair| {
                                (0..bits)
                                    .map(|j| {
                                        (F128::ONE + r) * pair[0][j]
                                            + r * pair.get(1).map_or(F128::ZERO, |row| row[j])
                                    })
                                    .collect()
                            })
                            .collect();
                    }
                    same(
                        message,
                        reference(&layout, &weights, kappa, &rows, next.m, later),
                    );
                    assert_eq!(single.is_some(), next.live == 1);
                    // SAFETY: the tiled fold initialized every live word.
                    let values = unsafe { dst.assume_init_ref() };
                    for (out, row) in values.chunks_exact(2 * bits).zip(&rows) {
                        for (j, &v) in row.iter().enumerate() {
                            assert_eq!(field.to_field(&get(out, bits, j)), v);
                        }
                    }
                    tiled = dst;
                    shape = next;
                    bound += n;
                }
            }
        }
    }

    #[test]
    fn exhausted_tails_match_dense_field_oracle_without_touching_the_row() {
        for gates in [1, 65] {
            let layout = layout(gates);
            let bits = layout.pool_width;
            let weights = (0..gates)
                .map(|i| F128::new(7 * i as u64 + 3, 11))
                .collect::<Vec<_>>();
            let s = F128::new(91, 73);
            let kappa = donor::__generic::mu_at(s).iter().sum();
            let field = Arc::new(PowerField::new(s).unwrap());
            for variables in [1usize, 3, 8, 32] {
                for live in [1usize, 2, 3, 9]
                    .into_iter()
                    .filter(|&n| n <= 1 << variables)
                {
                    for exceptional in [false, true] {
                        let mut point = (0..variables)
                            .map(|i| F128::new(i as u64 + 7, 13))
                            .collect::<Vec<_>>();
                        if exceptional {
                            point[variables / 2] = F128::ONE;
                        }
                        let mut rows = (0..live)
                            .map(|i| {
                                (0..bits)
                                    .map(|j| {
                                        if j == 1 {
                                            F128::ZERO
                                        } else {
                                            F128::new((i * bits + j) as u64 + 31, 17 * j as u64 + 5)
                                        }
                                    })
                                    .collect::<Vec<_>>()
                            })
                            .collect::<Vec<_>>();
                        let mut encoded = vec![0; live * 2 * bits];
                        for (out, row) in encoded.chunks_exact_mut(2 * bits).zip(&rows) {
                            for (j, &v) in row.iter().enumerate() {
                                set(out, bits, j, &field.to_poly(v));
                            }
                        }
                        let scratch = Rc::new(RefCell::new(Scratch::new(bits, live)));
                        let allocation = scratch.borrow().table.len();
                        let (mut tail, first) = Tail::from_rows(
                            field.clone(),
                            &weights,
                            s,
                            layout.clone(),
                            1 << variables,
                            live,
                            scratch,
                            &point[1..],
                            |out, r| {
                                let start = r * 2 * bits;
                                out.copy_from_slice(&encoded[start..start + out.len()]);
                            },
                        );
                        same(
                            first,
                            reference(&layout, &weights, kappa, &rows, 1 << variables, &point[1..]),
                        );
                        let mut bound = 0;
                        while bound < variables {
                            let n = (variables - bound).min(if bound % 3 == 0 { 1 } else { 2 });
                            let challenges = (bound..bound + n)
                                .map(|i| {
                                    if exceptional && i == variables.saturating_sub(2) {
                                        F128::ONE
                                    } else if i % 3 == 0 {
                                        F128::ZERO
                                    } else {
                                        F128::new(19 * i as u64 + 3, 29)
                                    }
                                })
                                .collect::<Vec<_>>();
                            let saved = tail
                                .state
                                .single
                                .as_ref()
                                .map(|_| (tail.state.current, saved_row(&tail)));
                            for &r in &challenges {
                                rows = rows
                                    .chunks(2)
                                    .map(|pair| {
                                        (0..bits)
                                            .map(|j| {
                                                (F128::ONE + r) * pair[0][j]
                                                    + r * pair
                                                        .get(1)
                                                        .map_or(F128::ZERO, |row| row[j])
                                            })
                                            .collect()
                                    })
                                    .collect();
                            }
                            bound += n;
                            let later = point.get(bound + 1..).unwrap_or(&[]);
                            same(
                                tail.fold(&challenges, later),
                                reference(
                                    &layout,
                                    &weights,
                                    kappa,
                                    &rows,
                                    1 << (variables - bound),
                                    later,
                                ),
                            );
                            if let Some((current, row)) = saved {
                                assert_eq!(tail.state.current, current);
                                assert_eq!(saved_row(&tail), row);
                            }
                            assert_eq!(tail.scratch.borrow().table.len(), allocation);
                        }
                        let expected = std::array::from_fn(|side| {
                            layout.views[side]
                                .iter()
                                .map(|v| {
                                    rows[0][v.source]
                                        + if v.constant { rows[0][0] } else { F128::ZERO }
                                })
                                .collect::<Vec<_>>()
                        });
                        assert_eq!(tail.terminal(), expected);
                    }
                }
            }
        }
    }
}
