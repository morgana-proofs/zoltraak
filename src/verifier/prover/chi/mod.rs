// SPDX-License-Identifier: MIT OR Apache-2.0
//! LeanVM's fixed Keccak chi prover. Both halves share the same raw, sliced
//! block and their own iota is applied outside chi. The challenge callback
//! batches the base layer with the ordinary component reductions.
#![allow(clippy::needless_range_loop)] // Keep the donor's lane and SIMD indexing.
mod cache;
mod open;
pub(super) use open::at_packs;

use crate::{
    kernels::packed::groups::{Groups, PART, PART_WORDS, Part, ternary},
    verifier::keccak::LayerAxis,
    verifier::keccak::RoundClaim,
    verifier::prover::ProverState,
};
pub(super) use cache::Cache;
use donor::{
    __generic::{Element, PolyEval, PowerField, add_mul, get, mu_at, set, transpose64},
    kernels::{GROUP, embed, products, slot},
};
use leanvm_verifier::keccak::{BITS, PRODUCT_BITS, along, linear_transpose};
use primitives::{
    field::{F128, F128Unreduced},
    hash::positions::row_positions,
    multilinear::{eq_table, interp, poly_eval},
};
use std::mem::MaybeUninit;
const PACKS: usize = 32;
const SKIP: usize = 4;
const TERNARY: usize = 81;
const MIXED: usize = 65;
const PAYLOAD_BITS: usize = 48 * PACKS;
const ROW: usize = 2 * BITS;
type Claim = RoundClaim<F128>;
fn words(block: &[u64], j: usize) -> &[u64; 8] {
    block[j * 8..][..8].try_into().unwrap()
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
))]
use donor::__generic::NativeSkip as SkipBlock;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq",
    not(target_feature = "gfni")
))]
mod skip_clmul;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq",
    not(target_feature = "gfni")
))]
use skip_clmul::SkipBlock;
#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    any(target_feature = "pclmulqdq", target_feature = "gfni")
)))]
mod portable {
    use donor::kernels::{SLOTS, SkipAcc, embed_extend, skip_row};
    /// [`skip_row`] over every row and slice of a block, a position at a time.
    pub(super) struct SkipBlock<'a> {
        acc: Box<SkipAcc>,
        extended: [[u32; SLOTS]; 5],
        weights: &'a [[u64; 2]],
    }

    impl<'a> SkipBlock<'a> {
        /// For blocks summed at the position weights `weights`, as polynomials.
        pub fn new(weights: &'a [[u64; 2]]) -> Box<Self> {
            Box::new(Self {
                acc: SkipAcc::new(),
                extended: [[0; SLOTS]; 5],
                weights,
            })
        }

        /// Sum a block.
        pub fn run(&mut self, block: &[u64]) {
            self.acc.clear();
            for r in 0..5 {
                for z in 0..64 {
                    let js = primitives::hash::positions::row_positions(r, z);
                    for x in 0..5 {
                        embed_extend(super::words(block, js[x]), &mut self.extended[x]);
                    }
                    skip_row(
                        &mut self.acc,
                        &self.extended,
                        std::array::from_fn(|x| &self.weights[js[x]]),
                    );
                }
            }
        }

        /// The sum at slot `i`.
        pub fn get(&self, i: usize) -> [u64; 3] {
            self.acc.get(i)
        }
    }
}
#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    any(target_feature = "pclmulqdq", target_feature = "gfni")
)))]
use portable::SkipBlock;
struct Layer<'a> {
    cache: &'a Cache,
    round: usize,
}
impl Layer<'_> {
    /// Per pack `q` of a block, the coefficients of
    /// `sum over blocks and positions of eq(point[5..], block) * weights[j] * product(q, j)`,
    /// where the product is `ones * u[j] + (ones + u[j + 1]) * u[j + 2]` on embeddings, the
    /// unprojected `chi`.
    ///
    /// Nothing here knows where the polynomials will be evaluated, so each product meets its
    /// weight bit by bit. The position weights are the same in every block, so a block's sum
    /// over positions is taken bit by bit, by GFNI outer products where they are compiled
    /// (`products_gfni`) and by digit buckets elsewhere ([`Groups`]); only that sum meets
    /// the block's weight, as field elements.
    fn pack_products(&self, claim: &Claim) -> Vec<[F128; PRODUCT_BITS]> {
        cfg_select! {
            all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni") => {
                self.pack_products_gfni(claim)
            }
            _ => { self.pack_products_buckets(claim) }
        }
    }

    /// [`Self::pack_products`] by GFNI outer products (`products_gfni`): the same sums.
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "gfni"
    ))]
    fn pack_products_gfni(&self, claim: &Claim) -> Vec<[F128; PRODUCT_BITS]> {
        use crate::kernels::packed::products_gfni::ProductSums;
        let weights = eq_table(&claim.point[SKIP + 1..]);
        let kernel = ProductSums::new(&claim.weights);
        let sums = parallel::map_reduce_with_state(
            self.cache.written(),
            || kernel.scratch(),
            || vec![F128Unreduced::ZERO; PAYLOAD_BITS],
            |scratch, sums, task| {
                let block = self.cache.state(self.round + 1, task);
                kernel.block_sums(scratch, block);
                for (sum, v) in sums.iter_mut().zip(scratch.out.iter()) {
                    *sum ^= weights[task].mul_unreduced(F128::from_limbs(*v));
                }
            },
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    *x ^= y;
                }
                a
            },
        );
        let sums: Vec<F128> = sums.iter().map(|s| s.reduce()).collect();
        crate::kernels::packed::products_gfni::coefficients(&sums)
    }

    /// [`Self::pack_products`] by digit buckets: the block's positions grouped by each digit of
    /// their weight ([`Groups`]), a part of the packs at a time. The GFNI form's test oracle.
    #[cfg_attr(
        all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "gfni"
        ),
        allow(dead_code)
    )]
    fn pack_products_buckets(&self, claim: &Claim) -> Vec<[F128; PRODUCT_BITS]> {
        let weights = eq_table(&claim.point[SKIP + 1..]);
        let groups = Groups::new(&claim.weights);
        let sums = parallel::map_reduce_with_state(
            self.cache.written(),
            || {
                (
                    vec![[Part::ZERO; BITS]; PACKS / PART],
                    vec![[Part::ZERO; 128]; PACKS / PART],
                )
            },
            || vec![F128Unreduced::ZERO; PAYLOAD_BITS],
            |(payloads, rows), sums, task| {
                let block = self.cache.state(self.round + 1, task);
                for r in 0..5 {
                    for z in 0..64 {
                        let js = row_positions(r, z);
                        let e: [[u32; PACKS]; 5] =
                            std::array::from_fn(|x| embed(words(block, js[x])));
                        for x in 0..5 {
                            let p = products(&e[x], &e[(x + 1) % 5], &e[(x + 2) % 5]);
                            for (q, part) in payloads.iter_mut().enumerate() {
                                part[js[x]] = Part::pack(p[PART * q..][..PART].try_into().unwrap());
                            }
                        }
                    }
                }
                for (payloads, rows) in payloads.iter().zip(rows.iter_mut()) {
                    groups.add_rows(payloads, rows);
                }
                // Row `r` holds bit `r` of each payload bit's weighted sum: transposed, they are
                // field elements, which the block's weight multiplies.
                let mut columns = [[0u64; 64]; 2];
                for m in 0..PAYLOAD_BITS / 64 {
                    let (q, w) = (m / PART_WORDS, m % PART_WORDS);
                    for (k, column) in columns.iter_mut().enumerate() {
                        for (b, word) in column.iter_mut().enumerate() {
                            *word = rows[q][64 * k + b].0[w];
                        }
                        transpose64(column);
                    }
                    for (t, sum) in sums[64 * m..][..64].iter_mut().enumerate() {
                        *sum ^=
                            weights[task].mul_unreduced(F128::new(columns[0][t], columns[1][t]));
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

    /// The layer's summand at `s`, extended over the packs of a group and summed over the groups:
    /// for every point `p` of `{0, 1, infinity}^SKIP`,
    /// `sum over groups of eq(point[SKIP..], group) * Q(p, group)`.
    ///
    /// A point at infinity in some variable keeps only the product `u[j + 1] * u[j + 2]`, summed
    /// here. A binary one is a pack, whose sum `binary` already holds. The packs of the padding
    /// block are all equal, so their extension vanishes there.
    fn skip_sums(
        &self,
        claim: &Claim,
        weights: &[Element],
        field: &PowerField,
        s: F128,
        binary: &[F128; GROUP],
    ) -> Vec<F128> {
        let groups: Vec<Element> = eq_table(&claim.point[SKIP..])
            .iter()
            .map(|&e| field.to_poly(e))
            .collect();
        let written = self.cache.written();
        let mixed = parallel::map_reduce_with_state(
            written,
            || SkipBlock::new(weights),
            || vec![[0u64; 5]; MIXED],
            |skip, total, task| {
                let row = task;
                let block = self.cache.state(self.round + 1, task);
                skip.run(block);
                for half in 0..2 {
                    for (i, total) in total.iter_mut().enumerate() {
                        add_mul(total, &skip.get(slot(half, i)), &groups[2 * row + half]);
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
        let eval = PolyEval::new(s, 40);
        let mut sums = vec![F128::ZERO; TERNARY];
        for (slot, p) in mixed_points().into_iter().enumerate() {
            sums[p] = eval.eval(&mixed[slot]);
        }
        for (q, &value) in binary.iter().enumerate() {
            sums[ternary(q)] = value;
        }
        sums
    }

    /// The table the remaining rounds fold, a row per group: `T[j]`, the value at `s` of position
    /// `j`'s embeddings, folded over the group's packs at `challenges`. A block's two groups are
    /// the first of those rounds' pairs, so the pass that builds the rows sums over them ([`Round::pass`], which
    /// `point` is for). The padding block's groups are one row, its segment's entry of `pads`.
    fn table(
        &self,
        round: &Round,
        challenges: &[F128],
        point: &[F128],
        layout: Rows,
        table: &mut [MaybeUninit<u64>],
        pads: &mut [u64],
    ) -> ((F128, F128), Option<Quad>) {
        let field = round.field;
        let fold: Vec<Element> = eq_table(challenges)
            .iter()
            .map(|&e| field.to_poly(e))
            .collect();
        let fold: [[u64; GROUP]; 2] = std::array::from_fn(|k| std::array::from_fn(|q| fold[q][k]));
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        let row_maps = crate::kernels::packed::table_maps::RowMaps::new(field, &fold);
        // The byte-map rows need no wide scratch.
        let maps = cfg!(all(target_arch = "x86_64", target_feature = "avx2"));
        let scratch = || vec![0u64; if maps { 0 } else { 6 * BITS }];
        // A block's rows: both groups', or the padding block's one.
        let build = |wide: &mut Vec<u64>, block: &[u64], rows: &mut [u64]| {
            let halves = rows.len() / ROW;
            cfg_select! {
                all(target_arch = "x86_64", target_feature = "avx2") => {
                    // Each group's value by byte maps (`table_maps`).
                    let _ = wide;
                    row_maps.rows(block, rows, halves, BITS);
                }
                _ => {
                    // Both groups' unreduced sums, three words each and laid out by word, then reduced.
                    for j in 0..BITS {
                        let sums = donor::kernels::fold_groups(&embed(words(block, j)), &fold);
                        for (wide, sum) in wide.as_chunks_mut::<{ 3 * BITS }>().0[..halves].iter_mut().zip(&sums) {
                            let sum: [u64; 3] = donor::__generic::carry(sum);
                            for (k, &word) in sum.iter().enumerate() {
                                wide[k * BITS + j] = word;
                            }
                        }
                    }
                    for (t, wide) in rows.as_chunks_mut::<ROW>().0.iter_mut().zip(wide.as_chunks::<{ 3 * BITS }>().0) {
                        field.reduce_row(t, wide, BITS);
                    }
                }
            }
        };
        round.pass(layout, table, pads, point, scratch, |wide, rows, _, r| {
            for (g, rows) in rows.as_chunks_mut::<{ 2 * ROW }>().0.iter_mut().enumerate() {
                build(wide, self.cache.state(self.round + 1, r / 2 + g), rows);
            }
        })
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

use crate::kernels::packed::groups::Quad;

/// What a round needs of the claim, by word as a table row is: the position weights, as the split constants a row
/// is multiplied by, and each position's constant `kappa * (weights[j] + weights[j + 2])`.
struct Round<'a> {
    field: &'a PowerField,
    eval: PolyEval,
    weights: Vec<u64>,
    constant: Vec<u64>,
}

impl<'a> Round<'a> {
    /// `polys` are the claim's weights in the power basis.
    fn new(field: &'a PowerField, claim: &Claim, polys: &[Element], s: F128, kappa: F128) -> Self {
        let w = &claim.weights;
        let (mut weights, mut constant) = (vec![0u64; ROW], vec![0u64; ROW]);
        for j in 0..BITS {
            set(&mut weights, BITS, j, &polys[j]);
            set(
                &mut constant,
                BITS,
                j,
                &field.to_poly(kappa * (w[j] + w[along(j, 2)])),
            );
        }
        Self {
            field,
            eval: PolyEval::new(s, 48),
            weights: field.split_row(&weights, BITS),
            constant,
        }
    }

    /// Add a quad of rows to a pass's sums, weighted by `eq`. With `F` a row's value at `0`,
    /// `sum over positions of B[j] * T[j + 2]`, where
    /// `B[j] = weights[j] * (kappa + T[j + 1]) + kappa * weights[j + 2]`, which is
    /// `weights[j] * T[j + 1] + constant[j]`, and `Q` its quadratic part, the value at infinity of a pair whose
    /// rows sum to its argument, they are [`PowerField::quad_sums`]'s: the values of the quad's two pairs, then
    /// what the round after takes ([`Quad`]).
    fn add(&self, sums: &mut Sums, rows: [&[u64]; 4], eq: F128) {
        // A lane is 64 positions, five lanes to a row.
        let shifted: [_; BITS / 64] = std::array::from_fn(|i| (along(64 * i, 1), along(64 * i, 2)));
        let terms = self
            .field
            .quad_sums(&self.weights, &self.constant, rows, BITS, 64, &shifted);
        let weight = self.field.to_poly(eq);
        for (sum, term) in sums.0.iter_mut().zip(&terms) {
            add_mul(sum, term, &weight);
        }
    }

    /// One pass over the table: write the rows laid out as `to` into `dst`, `write(scratch, rows, segment, r)`
    /// giving a segment's rows from `r` on, and sum over them, while they are in cache, the round that binds
    /// their first variable, `point` the claim's coordinates after it.
    ///
    /// Where a segment holds quads of rows, a quad's weight is `eq` at the coordinates after the first, which
    /// splits it between the quad's two pairs. Its sums then give the round after's values too ([`Quad`]), so the
    /// next pass binds both variables and reads the rows once. Elsewhere a pair is summed as the quad of its rows
    /// twice, and so is the last row, whose sums nothing reads.
    fn pass<S: Send>(
        &self,
        to: Rows,
        dst: &mut [MaybeUninit<u64>],
        pads: &[u64],
        point: &[F128],
        scratch: impl Fn() -> S + Sync,
        write: impl Fn(&mut S, &mut [u64], usize, usize) + Sync,
    ) -> ((F128, F128), Option<Quad>) {
        let group = to.m.min(4);
        let eq = eq_table(if group == 4 { &point[1..] } else { point });
        // A task per group of rows written, the last of a segment filled with its padding row.
        let (tasks, groups) = (to.live.div_ceil(group), to.m / group);
        let ptr = parallel::SendPtr(dst[..to.len() * ROW].as_mut_ptr());
        let mut sums = parallel::map_reduce_with_state(
            to.segments * tasks,
            || (scratch(), vec![0u64; group * ROW]),
            Sums::default,
            |(scratch, rows), sums, task| {
                let (segment, t) = (task / tasks, task % tasks);
                let n = (to.live - group * t).min(group);
                write(scratch, &mut rows[..n * ROW], segment, group * t);
                let row = |k: usize| {
                    if k % group < n {
                        &rows[k % group * ROW..][..ROW]
                    } else {
                        &pads[segment * ROW..][..ROW]
                    }
                };
                self.add(sums, std::array::from_fn(row), eq[groups * segment + t]);
                // SAFETY: each task owns its rows of `dst`, among the `to.len()` it holds.
                let out = unsafe { ptr.slice((to.live * segment + group * t) * ROW, n * ROW) };
                // Built in cache for the round values, then published: the next round reads them.
                // SAFETY: this worker owns its destination until the stream drops and fences its writes.
                unsafe { primitives::stream::Stream::new() }.copy(out, &rows[..n * ROW]);
            },
            Sums::merge,
        );
        // The groups of padding rows alone: each segment's padding row, once, at the sum of their weights.
        if tasks < groups {
            for (pad, eq) in pads
                .as_chunks::<ROW>()
                .0
                .iter()
                .zip(eq.chunks_exact(groups))
            {
                self.add(&mut sums, [pad; 4], eq[tasks..].iter().sum());
            }
        }
        let [f0, q01, f2, q23, f1, q02, q13, q0123] = sums.0.map(|sum| self.eval.eval(&sum));
        if group < 4 {
            return ((f0, q01), None);
        }
        (
            (interp(f0, f2, point[0]), interp(q01, q23, point[0])),
            Some(Quad([f0, f1, q01, q02, q13, q0123])),
        )
    }

    /// Bind one or two variables, at `challenges`, on the rows of `src`, laid out as `from`, into `dst`, and
    /// sum over what was written ([`Self::pass`]). Rows are in the order their variables bind them, so a row
    /// written is the two or four it folds from, weighted by `eq` of the challenges.
    fn fold(
        &self,
        src: &[MaybeUninit<u64>],
        from: Rows,
        dst: &mut [MaybeUninit<u64>],
        pads: &[u64],
        challenges: &[F128],
        point: &[F128],
    ) -> ((F128, F128), Option<Quad>) {
        let to = challenges.iter().fold(from, |layout, _| layout.next());
        let eq: Vec<Element> = eq_table(challenges)
            .iter()
            .map(|&e| self.field.to_poly(e))
            .collect();
        let write = |_: &mut (), rows: &mut [u64], segment: usize, r: usize| {
            for (v, out) in (to.m * segment + r..).zip(rows.as_chunks_mut::<ROW>().0) {
                let row = |b: usize| {
                    let u = eq.len() * v + b;
                    // SAFETY: `src` is the table the pass before laid out as `from`, and the rows `to` folds from
                    // are among its segments.
                    unsafe { from.row(src, pads, u / from.m, u % from.m) }
                };
                let other = |b: usize| (row(b + 1), &eq[b + 1]);
                match eq.len() {
                    2 => self.field.fold_row(out, row(0), [other(0)], BITS),
                    _ => self
                        .field
                        .fold_row(out, row(0), [other(0), other(1), other(2)], BITS),
                }
            }
        };
        self.pass(to, dst, pads, point, || (), write)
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
    ) -> &'t [u64] {
        if r < self.live {
            let row = &table[(self.live * segment + r) * ROW..][..ROW];
            // SAFETY: such a pass writes the first `live` rows of every segment, by the caller's contract.
            unsafe { row.assume_init_ref() }
        } else {
            &pads[segment * ROW..][..ROW]
        }
    }
}

/// A round of the sumcheck over bit positions, on small tables in the standard basis, entry `j`
/// holding `w, t0, t1, t2` there: the coefficients of `sum_j w (kappa t0 + (kappa + t1) t2)` in
/// the variable being bound.
fn local_round(tables: &[[F128; 4]], kappa: F128) -> [F128; 4] {
    let mut h = [F128::ZERO; 4];
    for pair in tables.as_chunks::<2>().0 {
        let [w, t0, t1, t2] = std::array::from_fn(|k| (pair[0][k], pair[0][k] + pair[1][k]));
        let u = (kappa + t1.0, t1.1);
        let a = [
            kappa * t0.0 + u.0 * t2.0,
            kappa * t0.1 + u.0 * t2.1 + u.1 * t2.0,
            u.1 * t2.1,
        ];
        h[0] += w.0 * a[0];
        h[1] += w.0 * a[1] + w.1 * a[0];
        h[2] += w.0 * a[2] + w.1 * a[1];
        h[3] += w.1 * a[2];
    }
    h
}

/// The table the rounds after the bit-level ones fold, and the half they fold it into: reused
/// from layer to layer.
pub(super) struct Scratch {
    table: Vec<MaybeUninit<u64>>,
    /// Each segment's padding row.
    pads: Vec<u64>,
}

impl Scratch {
    pub(super) fn new(blocks: usize) -> Self {
        let rows = 2 * blocks.next_power_of_two();
        // Every pass writes the rows the next one reads.
        let table = primitives::uninit_vec(rows * ROW + rows * ROW / 2);
        let pads = vec![0u64; ROW];
        Self { table, pads }
    }
}

/// Prove one layer, as `crates/verifier`'s `keccak.rs` checks it: a claim on the states `step`
/// layers below the outputs becomes one on the states a layer further down.
pub(super) fn prove_layer(
    ps: &mut ProverState,
    cache: &Cache,
    scratch: &mut Scratch,
    depth: usize,
    input: &Claim,
    mut draw: impl FnMut(&mut ProverState, LayerAxis, &[F128], bool) -> F128,
) -> Claim {
    let layer = Layer {
        cache,
        round: depth,
    };
    let real = input.point.len();
    // The first pass always reads 32 packs. Missing physical coordinates
    // are zero and spend no transcript rounds.
    let mut physical = input.clone();
    physical.point.resize(real.max(SKIP + 1), F128::ZERO);
    let claim = &physical;
    let per_pack = tracing::info_span!("Product").in_scope(|| layer.pack_products(claim));
    let pack_weights = eq_table(&claim.point[..SKIP + 1]);
    let product: [F128; PRODUCT_BITS] =
        std::array::from_fn(|c| (0..PACKS).map(|q| pack_weights[q] * per_pack[q][c]).sum());
    ps.add_scalars(&product);
    // `s`: the product polynomial has degree PRODUCT_BITS - 1.
    // Bad event, probability `2^-64`: `s` in `K` (which holds every proper subfield) has no power basis. A verifier
    // accepts any passing nonce, so the prover grinds on.
    let bits = crate::transcript::grinding_bits(PRODUCT_BITS as u128 - 1);
    let s = ps.grind_sample(bits, |s| s.to_limbs()[1] != 0);
    let kappa = mu_at(s).iter().sum();
    let mut value = poly_eval(&product, s);
    let field = tracing::info_span!("Power basis")
        .in_scope(|| PowerField::new(s).expect("an `s` outside `K` has a power basis"));

    // The packs of a group, from sums of bit-level products. A pack's own sum is its product
    // polynomial at `s`, over both groups of the block.
    let binary: [F128; GROUP] = std::array::from_fn(|q| {
        let half = claim.point[SKIP];
        (F128::ONE + half) * poly_eval(&per_pack[q], s) + half * poly_eval(&per_pack[GROUP + q], s)
    });
    // The claim's weights in the power basis, which Skip and the later rounds share.
    let polys: Vec<Element> = claim.weights.iter().map(|&w| field.to_poly(w)).collect();
    let mut sums =
        tracing::info_span!("Skip").in_scope(|| layer.skip_sums(claim, &polys, &field, s, &binary));
    let mut point = Vec::with_capacity(claim.point.len());
    let skip = real.min(SKIP);
    sums.truncate(3usize.pow(skip as u32));
    for i in 0..skip {
        let later = eq_table(&claim.point[i + 1..skip]);
        let mut h = [F128::ZERO; 3];
        for (b, &eq) in later.iter().enumerate() {
            for (d, h) in h.iter_mut().enumerate() {
                *h += eq * sums[d + 3 * ternary(b)];
            }
        }
        let coeffs = [h[0], h[0] + h[1] + h[2], h[2]];
        let challenge = draw(ps, LayerAxis::Pack(i), &coeffs, true);
        value = poly_eval(&coeffs, challenge);
        point.push(challenge);
        sums = sums
            .as_chunks::<3>()
            .0
            .iter()
            .map(|v| v[0] + challenge * (v[0] + v[1]) + (challenge.square() + challenge) * v[2])
            .collect();
    }

    // The groups, blocks and segments, on a table in the power basis. Each pass over it writes the rows after the
    // one or two variables bound since the last one, and sums the next round's values over them, or the next
    // two rounds'.
    let round = Round::new(&field, claim, &polys, s, kappa);
    let mut layout = Rows {
        m: 2 * cache.written().next_power_of_two(),
        live: 2 * cache.written(),
        segments: 1,
    };
    let (mut src, mut dst) = scratch.table.split_at_mut(layout.m * layout.segments * ROW);
    let pads = &mut scratch.pads;
    let mut head = point.clone();
    head.resize(SKIP, F128::ZERO);
    let (mut values, mut quad) = tracing::info_span!("Tables")
        .in_scope(|| layer.table(&round, &head, &claim.point[SKIP + 1..], layout, src, pads));
    let tail = tracing::info_span!("Tail").entered();
    // The challenges bound since the table was last written.
    let mut bound = Vec::with_capacity(2);
    for i in SKIP..real {
        let coeffs = [
            values.0,
            (value + values.0) * claim.point[i].inv() + values.1,
            values.1,
        ];
        let challenge = draw(ps, LayerAxis::Pack(i), &coeffs, true);
        value = poly_eval(&coeffs, challenge);
        point.push(challenge);
        bound.push(challenge);
        if let Some(quad) = quad.take() {
            // The next round's values are known: its variable is bound in the same pass.
            values = quad.at(challenge);
            continue;
        }
        let later = claim.point.get(i + 2..).unwrap_or(&[]);
        (values, quad) = round.fold(src, layout, dst, pads, &bound, later);
        layout = bound.drain(..).fold(layout, |layout, _| layout.next());
        (src, dst) = (dst, src);
    }
    // SAFETY: the last pass, or the table itself, wrote at least its first row.
    let table = unsafe { src[..ROW].assume_init_ref() };
    drop(tail);

    // The bit positions, in the standard basis. The cube's entries past the positions are zero,
    // so the tables hold only the positions, and a zero where a round's last pair needs one.
    let local_span = tracing::info_span!("Local").entered();
    let t0: Vec<F128> = (0..BITS)
        .map(|j| field.to_field(&get(table, BITS, j)))
        .collect();
    let mut tables: Vec<[F128; 4]> = (0..BITS)
        .map(|j| [claim.weights[j], t0[j], t0[along(j, 1)], t0[along(j, 2)]])
        .collect();
    let mut local = Vec::with_capacity(11);
    for _ in 0..11 {
        if tables.len() % 2 == 1 {
            tables.push([F128::ZERO; 4]);
        }
        let coeffs = local_round(&tables, kappa);
        let challenge = draw(ps, LayerAxis::Local, &coeffs, false);
        local.push(challenge);
        tables = tables
            .as_chunks::<2>()
            .0
            .iter()
            .map(|[lo, hi]| std::array::from_fn(|k| interp(lo[k], hi[k], challenge)))
            .collect();
    }
    drop(local_span);
    let t = [1, 2, 3].map(|k| tables[0][k]);
    ps.add_scalars(&t);
    // `beta`: the next claim is quadratic in it.
    ps.grind(crate::transcript::grinding_bits(2));
    let beta = ps.sample();
    let transpose_span = tracing::info_span!("Transpose").entered();
    let output = Claim {
        value: t[0] + beta * (t[1] + beta * t[2]),
        mu: mu_at(s),
        point,
        weights: {
            let w = eq_table(&local);
            let weights = (0..BITS)
                .map(|j| w[j] + beta * (w[along(j, 4)] + beta * w[along(j, 3)]))
                .collect::<Vec<_>>();
            linear_transpose(&weights)
        },
    };
    drop(transpose_span);
    output
}

const HIGH: [(usize, usize); 9] = [
    (0, 0),
    (1, 0),
    (0, 1),
    (1, 1),
    (2, 0),
    (2, 1),
    (0, 2),
    (1, 2),
    (2, 2),
];
/// The mixed points of the low two variables, in the order their values fill a vector.
const LOW_MIXED: [(usize, usize); 4] = [(2, 0), (2, 1), (0, 2), (1, 2)];
/// The ternary index of each output of the RMFE extension kernel: variable `k`'s point is its `k`-th
/// digit, with infinity as 2.
pub(crate) fn mixed_points() -> [usize; MIXED] {
    let index = |(c0, c1): (usize, usize), (c2, c3): (usize, usize)| c0 + 3 * c1 + 9 * c2 + 27 * c3;
    std::array::from_fn(|i| match i {
        0..20 => index(((i % 4) & 1, (i % 4) >> 1), HIGH[4 + i / 4]),
        20..56 => index(LOW_MIXED[(i - 20) % 4], HIGH[(i - 20) / 4]),
        _ => index((2, 2), HIGH[i - 56]),
    })
}
