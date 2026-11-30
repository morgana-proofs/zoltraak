//! LeanVM's instance-packed RMFE/product/skip/table pipeline for quadratic Boolean layers.

mod batches;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
))]
#[cfg_attr(target_feature = "gfni", allow(dead_code))]
mod clmul;
mod cofactors;
mod column_fold;
pub(super) mod compact;
mod dispatch;
pub mod kernels;
mod layer;
mod linear_plan;
pub(super) mod open;
pub mod operands;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
))]
mod products_gfni;
pub(crate) mod shared;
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
    target_feature = "gfni"
))]
mod skip_gfni;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod table_maps;
pub mod witness;

use super::{Execution, ProverState};
use crate::boolean::{
    BooleanClaim, activate, active_weight, initial_weights_shared, residual_claim,
};
use crate::claims::SliceClaim;
use crate::description::Layout;
use crate::{Program, Statement};
pub use compact::CompactLayer;
pub(crate) use donor::__generic as basis;
pub use donor::__generic::PowerField;
pub(crate) use donor::__generic::{transpose64, xor8};
pub(crate) use donor::rmfe;
pub use layer::{NativeQuadraticLayer, Quad, Scratch};
use primitives::field::F128;
use primitives::multilinear::{eq_table, interp, poly_eval};
use std::sync::Arc;

const BLOCK: usize = 512;
const BLOCK_WORDS: usize = 8;
const PACKS: usize = 32;
const SKIP: usize = 4;
const TERNARY: usize = 81;
const MIXED: usize = 65;
const PAYLOAD_BITS: usize = 48 * PACKS;
pub type Claim = BooleanClaim<F128>;

#[inline(always)]
fn words(block: &[u64], j: usize) -> &[u64; BLOCK_WORDS] {
    block[BLOCK_WORDS * j..][..BLOCK_WORDS].try_into().unwrap()
}

/// Equality weights for a live prefix, including its virtual-zero high coordinates.
pub(super) fn eq_prefix(point: &[F128], live: usize) -> Vec<F128> {
    if live == 0 {
        return Vec::new();
    }
    let bits = live.next_power_of_two().ilog2() as usize;
    assert!(bits <= point.len());
    let scale = point[bits..]
        .iter()
        .fold(F128::ONE, |a, &r| a * (F128::ONE + r));
    let mut eq = eq_table(&point[..bits]);
    eq.truncate(live);
    for e in &mut eq {
        *e *= scale;
    }
    eq
}

pub struct TailMessage {
    pub values: (F128, F128),
    pub quad: Option<Quad>,
}

/// Each component may retain arbitrary state and replace the packed sumcheck responses.
pub trait QuadraticLayerProver {
    /// Opt into the shared built-in R1CS job queue. Arbitrary callbacks remain local.
    fn compact(&mut self) -> Option<&mut CompactLayer> {
        None
    }
    /// Use the unchanged built-in local polynomial kernel in the shared wire queue.
    fn local_kernel(&self) -> bool {
        false
    }
    /// A native layer with a known-zero valid output may omit its arithmetic tables.
    fn is_zero(&self) -> bool {
        false
    }
    fn product(&mut self, weights: &[F128], point: &[F128]) -> [F128; 47];
    fn skip(&mut self, field: Arc<PowerField>, s: F128) -> Vec<F128>;
    fn start_tail(&mut self, challenges: &[F128]) -> TailMessage;
    fn bind_tail(&mut self, challenges: &[F128], later: &[F128]) -> TailMessage;
    /// A, B and C at the terminal instance point, in wire order.
    fn terminal(&self) -> [Vec<F128>; 3];
    /// Cubic coefficients for rows [weight, A, B, C], with kappa = embed(ones)(s).
    fn local_response(&mut self, tables: &[[F128; 4]], kappa: F128) -> [F128; 4] {
        local_round(tables, kappa)
    }
}

pub(crate) struct ZeroLayer(pub(crate) usize);
impl QuadraticLayerProver for ZeroLayer {
    fn is_zero(&self) -> bool {
        true
    }
    fn product(&mut self, _: &[F128], _: &[F128]) -> [F128; 47] {
        [F128::ZERO; 47]
    }
    fn skip(&mut self, _: Arc<PowerField>, _: F128) -> Vec<F128> {
        vec![F128::ZERO; TERNARY]
    }
    fn start_tail(&mut self, _: &[F128]) -> TailMessage {
        TailMessage {
            values: (F128::ZERO, F128::ZERO),
            quad: None,
        }
    }
    fn bind_tail(&mut self, _: &[F128], _: &[F128]) -> TailMessage {
        self.start_tail(&[])
    }
    fn terminal(&self) -> [Vec<F128>; 3] {
        std::array::from_fn(|_| vec![F128::ZERO; self.0])
    }
}

fn local_round(tables: &[[F128; 4]], kappa: F128) -> [F128; 4] {
    if parallel::num_threads() == 1 || tables.len() < 512 {
        return local_round_part(tables, kappa);
    }
    // Partition complete adjacent pairs; addition of the donor's partial
    // coefficient sums is exact and independent of task order.
    let chunk = 2 * parallel::recommended_chunk_size(tables.len() / 2);
    parallel::map_reduce(
        tables.len().div_ceil(chunk),
        || [F128::ZERO; 4],
        |i| {
            local_round_part(
                &tables[i * chunk..((i + 1) * chunk).min(tables.len())],
                kappa,
            )
        },
        |a, b| std::array::from_fn(|k| a[k] + b[k]),
    )
}

// Copied from experimental prover.rs::local_round, for A*B + kappa*C.
fn local_round_part(tables: &[[F128; 4]], kappa: F128) -> [F128; 4] {
    let mut h = [F128::ZERO; 4];
    for pair in tables.as_chunks::<2>().0 {
        let [w, a, b, c] = std::array::from_fn(|k| (pair[0][k], pair[0][k] + pair[1][k]));
        let p = [
            a.0 * b.0 + kappa * c.0,
            a.0 * b.1 + a.1 * b.0 + kappa * c.1,
            a.1 * b.1,
        ];
        h[0] += w.0 * p[0];
        h[1] += w.0 * p[1] + w.1 * p[0];
        h[2] += w.0 * p[2] + w.1 * p[1];
        h[3] += w.1 * p[2];
    }
    h
}

fn combine(messages: impl IntoIterator<Item = TailMessage>) -> TailMessage {
    let mut out = TailMessage {
        values: (F128::ZERO, F128::ZERO),
        quad: None,
    };
    for message in messages {
        out.values.0 += message.values.0;
        out.values.1 += message.values.1;
        if let Some(Quad(values)) = message.quad {
            let q = out.quad.get_or_insert(Quad([F128::ZERO; 6]));
            for (out, value) in q.0.iter_mut().zip(values) {
                *out += value;
            }
        }
    }
    out
}

fn compact_layers(
    providers: &mut [Option<Box<dyn QuadraticLayerProver>>],
) -> Vec<(usize, &mut CompactLayer)> {
    providers
        .iter_mut()
        .enumerate()
        .filter_map(|(c, p)| Some((c, p.as_mut()?.compact()?)))
        .collect()
}

fn tail_messages(
    providers: &mut [Option<Box<dyn QuadraticLayerProver>>],
    keccak: &[bool],
    challenges: &[F128],
    later: &[F128],
    initial: bool,
) -> TailMessage {
    let mut messages = Vec::new();
    for (c, provider) in providers.iter_mut().enumerate() {
        let Some(provider) = provider else { continue };
        if provider.compact().is_some() {
            continue;
        }
        messages.push(component_span(c, keccak[c]).in_scope(|| {
            if initial {
                provider.start_tail(challenges)
            } else {
                provider.bind_tail(challenges, later)
            }
        }));
    }
    let mut compact = compact_layers(providers);
    if !compact.is_empty() {
        messages.push(if initial {
            CompactLayer::start_tails(&mut compact, challenges)
        } else {
            CompactLayer::fold_tails(&mut compact, challenges, later)
        });
    }
    combine(messages)
}

fn component_span(component_id: usize, keccak: bool) -> tracing::Span {
    if keccak {
        tracing::info_span!("Keccak IOP", component_id)
    } else {
        tracing::info_span!("Control IOP", component_id)
    }
}

fn bind(
    ps: &mut ProverState,
    coefficients: &[F128],
    normalized: bool,
    point: &mut Vec<F128>,
) -> F128 {
    ps.add_round_poly(coefficients, normalized);
    let r = ps.sample();
    point.push(r);
    r
}

fn fold_local(tables: &mut Vec<[F128; 4]>, r: F128) {
    if tables.len() % 2 == 1 {
        tables.push([F128::ZERO; 4]);
    }
    let pairs = tables.as_chunks::<2>().0;
    let fold = |i: usize| {
        let [lo, hi] = pairs[i];
        std::array::from_fn(|k| interp(lo[k], hi[k], r))
    };
    *tables = if parallel::num_threads() > 1 && pairs.len() >= 256 {
        parallel::map_collect(pairs.len(), fold)
    } else {
        (0..pairs.len()).map(fold).collect()
    };
}

/// Fixed ping-pong capacity for wire folds. Each live table keeps its own width;
/// jobs from all components enter the same dispatch, including the shrinking tail.
struct LocalTable {
    buffers: [Vec<[F128; 4]>; 2],
    current: usize,
    len: usize,
}
impl LocalTable {
    fn new(mut rows: Vec<[F128; 4]>) -> Self {
        let len = rows.len();
        rows.resize(len.max(2).next_multiple_of(2), [F128::ZERO; 4]);
        Self {
            buffers: [
                rows,
                vec![[F128::ZERO; 4]; len.div_ceil(2).max(2).next_multiple_of(2)],
            ],
            current: 0,
            len,
        }
    }
    fn rows(&self) -> &[[F128; 4]] {
        &self.buffers[self.current][..self.len]
    }
    fn pad(&mut self) {
        if self.len % 2 == 1 {
            self.buffers[self.current][self.len] = [F128::ZERO; 4];
            self.len += 1;
        }
    }
    fn fold_many(tables: &mut [Option<Self>], r: F128) {
        let n = tables.iter().flatten().map(|t| t.len / 2).sum();
        let chunk = parallel::recommended_chunk_size(n);
        let mut jobs = tables
            .iter_mut()
            .flatten()
            .flat_map(|t| {
                let (a, b) = t.buffers.split_at_mut(1);
                let (src, dst) = if t.current == 0 {
                    (&a[0], &mut b[0])
                } else {
                    (&b[0], &mut a[0])
                };
                let len = t.len / 2;
                t.current = 1 - t.current;
                t.len = len;
                src[..2 * len]
                    .chunks(2 * chunk)
                    .zip(dst[..len].chunks_mut(chunk))
            })
            .collect::<Vec<_>>();
        let fold = |job: &mut (&[[F128; 4]], &mut [[F128; 4]])| {
            let (src, dst) = job;
            for (pair, out) in src.as_chunks::<2>().0.iter().zip(dst.iter_mut()) {
                *out = std::array::from_fn(|k| interp(pair[0][k], pair[1][k], r));
            }
        };
        if n < 256 {
            for job in &mut jobs {
                fold(job);
            }
        } else {
            parallel::chunks_mut(&mut jobs, 1, |_, job| fold(&mut job[0]));
        }
    }
}

fn bind_output(
    ps: &mut ProverState,
    outputs: (Claim, Option<Claim>),
    counts: &[u32],
    execution: &Execution,
) -> (Claim, Option<super::binding::Pending>) {
    let (mut claim, boundary) = outputs;
    let boundary = boundary.map(|boundary| {
        let pending = tracing::info_span!("Boundary projection").in_scope(|| {
            super::binding::Pending::boundary(
                crate::witness_claim::WitnessClaim::boolean(boundary, counts, F128::ONE),
                execution,
            )
        });
        ps.add_scalar(pending.claim.value);
        claim.value += pending.claim.value;
        pending
    });
    (claim, boundary)
}

fn output_query(
    ps: &mut ProverState,
    group: &crate::gkr_layout::OutputGroup,
    coordinates: usize,
    initial: bool,
    components: usize,
) -> (Vec<F128>, Vec<F128>, Vec<F128>) {
    let variables = coordinates + group.x + group.z;
    if variables != 0 {
        let degree = if initial {
            variables as u128
        } else {
            group.degree(coordinates)
        };
        ps.grind(crate::transcript::grinding_bits(degree));
    }
    let instance = ps.sample_vec(coordinates);
    let wire = eq_table(&ps.sample_vec(group.x));
    let weights = group.scatter(&eq_table(&ps.sample_vec(group.z)), components);
    (instance, wire, weights)
}

pub(crate) fn reduce(
    ps: &mut ProverState,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    execution: &mut Execution,
) -> Vec<super::binding::Pending> {
    let _span = tracing::info_span!("Component GKR").entered();
    execution.prepare(program, layout);
    let shared = layout
        .gkr
        .shared_keccak
        .as_ref()
        .filter(|_| execution.shared.is_some());
    if layout.gkr.shared_keccak.is_some() {
        ps.add_scalar(if shared.is_some() {
            F128::ONE
        } else {
            F128::ZERO
        });
    }
    let layers = shared.map_or(layout.gkr.layers.as_slice(), |p| p.layers.as_slice());
    let depth = layout.gkr.layers.len();
    if depth == 0 {
        return vec![super::binding::Pending::new(
            crate::witness_claim::WitnessClaim::boolean(
                Claim::empty(program.components.len()),
                &statement.counts,
                F128::ONE,
            ),
        )];
    }
    let y = layout.gkr.layers[depth - 1].y;
    let (instance, wire, components) = output_query(
        ps,
        layout.gkr.outputs[depth].as_ref().unwrap(),
        y,
        true,
        program.components.len(),
    );
    let keccak = execution
        .components
        .iter()
        .map(|s| s.prover.is_keccak())
        .collect::<Vec<_>>();
    let head = y.min(4);
    let mut mu = eq_table(&instance[..head]);
    mu.resize(16, F128::ZERO);
    let mu = mu.try_into().unwrap();
    let point = instance[head..].to_vec();
    let (mut claim, boundary) = bind_output(
        ps,
        residual_claim(
            program,
            &statement.counts,
            depth,
            &wire,
            &components,
            &mu,
            &point,
            F128::ONE,
        ),
        &statement.counts,
        execution,
    );
    let mut boundaries = boundary.into_iter().collect::<Vec<_>>();
    for (index, shape) in layers.iter().enumerate().rev() {
        let _span = tracing::info_span!("Boolean layer", index).entered();
        let group = layout.gkr.outputs[index].as_ref();
        let introduce = group.is_some();
        let rounds = claim.point.len();
        let mut physical_point = claim.point.clone();
        physical_point.resize(rounds.max(SKIP + 1), F128::ZERO);
        let core = execution.shared.as_ref();
        let mut providers = execution
            .components
            .iter_mut()
            .enumerate()
            .map(|(c, state)| {
                if let Some(shared) = shared.filter(|p| p.pooled_layer(index) && p.contains(c)) {
                    return (c == shared.first()).then(|| core.unwrap().layer(index));
                }
                (statement.counts[c] != 0 && index < program.components[c].layers.len())
                    .then(|| state.prover.layer(index))
            })
            .collect::<Vec<_>>();
        let mut product = [F128::ZERO; 47];
        for (c, (provider, weights)) in providers.iter_mut().zip(&claim.weights).enumerate() {
            let Some(provider) = provider else { continue };
            if provider.compact().is_some() {
                continue;
            }
            let p = component_span(c, keccak[c])
                .in_scope(|| provider.product(weights, &physical_point));
            for (out, p) in product.iter_mut().zip(p) {
                *out += p;
            }
        }
        let mut compact = providers
            .iter_mut()
            .enumerate()
            .filter_map(|(c, p)| Some((c, p.as_mut()?.compact()?)))
            .collect::<Vec<_>>();
        if !compact.is_empty() {
            let p = CompactLayer::products(&mut compact, &claim.weights, &physical_point);
            for (out, p) in product.iter_mut().zip(p) {
                *out += p;
            }
        }
        drop(compact);
        ps.add_scalars(&product);
        let bits =
            crate::transcript::grinding_bits(crate::verifier::gkr::projection_degree(introduce));
        let s = ps.grind_sample(bits, |s| s.to_limbs()[1] != 0);
        let field = tracing::info_span!("Power basis")
            .in_scope(|| Arc::new(PowerField::new(s).expect("the donor's full-degree challenge")));
        let kappa: F128 = donor::__generic::mu_at(s).iter().sum();
        let mut value = poly_eval(&product, s);
        let mut sums = vec![F128::ZERO; TERNARY];
        for (c, provider) in providers.iter_mut().enumerate() {
            let Some(provider) = provider else { continue };
            if provider.compact().is_some() {
                continue;
            }
            let values = component_span(c, keccak[c]).in_scope(|| provider.skip(field.clone(), s));
            for (sum, value) in sums.iter_mut().zip(values) {
                *sum += value;
            }
        }
        let mut compact = providers
            .iter_mut()
            .enumerate()
            .filter_map(|(c, p)| Some((c, p.as_mut()?.compact()?)))
            .collect::<Vec<_>>();
        if !compact.is_empty() {
            let values = CompactLayer::skips(&mut compact, field.clone(), s);
            for (sum, value) in sums.iter_mut().zip(values) {
                *sum += value;
            }
        }
        drop(compact);
        let mut point = Vec::with_capacity(claim.point.len());
        let skip_rounds = rounds.min(SKIP);
        sums.truncate(3usize.pow(skip_rounds as u32));
        for i in 0..skip_rounds {
            let later = eq_table(&claim.point[i + 1..skip_rounds]);
            let h: [F128; 3] = std::array::from_fn(|d| {
                later
                    .iter()
                    .enumerate()
                    .map(|(b, &e)| e * sums[d + 3 * layer::ternary(b)])
                    .sum()
            });
            let coefficients = [h[0], h[0] + h[1] + h[2], h[2]];
            let r = bind(ps, &coefficients, true, &mut point);
            value = poly_eval(&coefficients, r);
            sums = sums
                .as_chunks::<3>()
                .0
                .iter()
                .map(|v| v[0] + r * (v[0] + v[1]) + (r.square() + r) * v[2])
                .collect();
        }
        let mut physical_head = point.clone();
        physical_head.resize(SKIP, F128::ZERO);
        let TailMessage {
            mut values,
            mut quad,
        } = tail_messages(&mut providers, &keccak, &physical_head, &[], true);
        if rounds < SKIP + 1 {
            tail_messages(&mut providers, &keccak, &[F128::ZERO], &[], false);
        }
        let mut bound = Vec::with_capacity(2);
        for i in SKIP..claim.point.len() {
            let coefficients = [
                values.0,
                (value + values.0) * claim.point[i].inv() + values.1,
                values.1,
            ];
            let r = bind(ps, &coefficients, true, &mut point);
            value = poly_eval(&coefficients, r);
            bound.push(r);
            if let Some(quad) = quad.take() {
                values = quad.at(r);
                continue;
            }
            let later = claim.point.get(i + 2..).unwrap_or(&[]);
            let message = tail_messages(&mut providers, &keccak, &bound, later, false);
            values = message.values;
            quad = message.quad;
            bound.clear();
        }
        let local_span = tracing::info_span!("Local").entered();
        let terminal_tables = tracing::info_span!("Terminal tables").entered();
        let mut terminal = vec![None; providers.len()];
        for (c, provider) in providers.iter_mut().enumerate() {
            let Some(provider) = provider else { continue };
            if provider.is_zero() || provider.compact().is_some() {
                continue;
            }
            terminal[c] = Some(component_span(c, keccak[c]).in_scope(|| provider.terminal()));
        }
        let compact = compact_layers(&mut providers);
        let values = CompactLayer::terminals(&compact);
        for ((c, _), values) in compact.into_iter().zip(values) {
            terminal[c] = Some(values);
        }
        let mut tables = terminal
            .into_iter()
            .zip(&claim.weights)
            .enumerate()
            .map(|(component, (values, weights))| {
                let [a, b, c] = values?;
                Some(LocalTable::new(
                    a.into_iter()
                        .zip(b)
                        .zip(c)
                        .enumerate()
                        .take(program.components[component].layers[index].left.len())
                        .map(|(j, ((a, b), c))| {
                            [weights.get(j).copied().unwrap_or(F128::ZERO), a, b, c]
                        })
                        .collect(),
                ))
            })
            .collect::<Vec<_>>();
        drop(terminal_tables);
        let local_rounds = tracing::info_span!("Local rounds").entered();
        let mut local = Vec::with_capacity(shape.x + shape.z);
        for _ in 0..shape.x {
            for table in tables.iter_mut().flatten() {
                table.pad();
            }
            let mut coefficients = [F128::ZERO; 4];
            for (c, (provider, table)) in providers.iter_mut().zip(&tables).enumerate() {
                let (Some(provider), Some(table)) = (provider, table) else {
                    continue;
                };
                if provider.local_kernel() {
                    continue;
                }
                let response = component_span(c, keccak[c])
                    .in_scope(|| provider.local_response(table.rows(), kappa));
                for (out, value) in coefficients.iter_mut().zip(response) {
                    *out += value;
                }
            }
            let n = tables.iter().flatten().map(|t| t.len / 2).sum();
            let chunk = 2 * parallel::recommended_chunk_size(n);
            let jobs = providers
                .iter()
                .zip(&tables)
                .filter_map(|(p, t)| p.as_ref()?.local_kernel().then_some(t.as_ref()?.rows()))
                .flat_map(|t| t.chunks(chunk))
                .collect::<Vec<_>>();
            let dispatch = if n < 256 {
                dispatch::Dispatch::Inline
            } else {
                dispatch::Dispatch::Pool
            };
            let response = dispatch.reduce(
                jobs.len(),
                || (),
                || [F128::ZERO; 4],
                |(), sum, i| {
                    for (out, v) in sum.iter_mut().zip(local_round_part(jobs[i], kappa)) {
                        *out += v;
                    }
                },
                |a, b| std::array::from_fn(|k| a[k] + b[k]),
            );
            for (out, value) in coefficients.iter_mut().zip(response) {
                *out += value;
            }
            let r = bind(ps, &coefficients, false, &mut local);
            LocalTable::fold_many(&mut tables, r);
        }
        let wire = eq_table(&local);
        let mut table = shape
            .components
            .iter()
            .map(|&c| {
                tables[c].take().map_or_else(
                    || {
                        [
                            donor::__generic::dot(
                                &wire[..claim.weights[c].len()],
                                &claim.weights[c],
                            ),
                            F128::ZERO,
                            F128::ZERO,
                            F128::ZERO,
                        ]
                    },
                    |table| table.rows()[0],
                )
            })
            .collect::<Vec<_>>();
        for _ in 0..shape.z {
            if table.len() % 2 == 1 {
                table.push([F128::ZERO; 4]);
            }
            let r = bind(ps, &local_round(&table, kappa), false, &mut local);
            fold_local(&mut table, r);
        }
        drop(local_rounds);
        drop(local_span);
        let mut values = [table[0][1], table[0][2], table[0][3]];
        ps.add_scalars(&values);
        let mu = donor::__generic::mu_at(s);
        let components = shape.scatter(&eq_table(&local[shape.x..]), program.components.len());
        let output = if let Some(group) = group {
            let tail = layers[index - 1].y.saturating_sub(4);
            let extra = tail - point.len();
            let (coordinates, output_wire, output_components) =
                output_query(ps, group, extra, false, program.components.len());
            let scale = coordinates
                .iter()
                .fold(F128::ONE, |v, &r| v * (F128::ONE + r));
            for value in &mut values {
                *value *= scale;
            }
            point.extend(coordinates);
            let (output, boundary) = bind_output(
                ps,
                residual_claim(
                    program,
                    &statement.counts,
                    index,
                    &output_wire,
                    &output_components,
                    &mu,
                    &point,
                    F128::ONE,
                ),
                &statement.counts,
                execution,
            );
            boundaries.extend(boundary);
            Some(output)
        } else {
            None
        };
        ps.grind(crate::transcript::grinding_bits(if introduce {
            3
        } else {
            2
        }));
        let beta = ps.sample();
        let transpose_span = tracing::info_span!("Transpose").entered();
        let active = components
            .iter()
            .enumerate()
            .filter(|&(c, _)| {
                statement.counts[c] != 0
                    && index < program.components[c].layers.len()
                    && !shared
                        .is_some_and(|p| p.pooled_layer(index) && p.contains(c) && c != p.first())
            })
            .map(|(c, &scale)| {
                (
                    c,
                    execution.compiled.component(c),
                    [scale, scale * beta, scale * beta * beta],
                )
            })
            .collect::<Vec<_>>();
        let pooled_source = execution.shared.as_ref().map(|core| core.source.clone());
        let transpose = |i: usize| {
            let (c, plan, scale) = &active[i];
            component_span(*c, keccak[*c]).in_scope(|| {
                if shared.is_some_and(|p| p.pooled_layer(index) && p.first() == *c) {
                    pooled_source
                        .as_ref()
                        .unwrap()
                        .transpose(index, &wire, *scale)
                } else {
                    plan.transpose(index, &wire, *scale)
                }
            })
        };
        let transposes = if active.len() == 1 {
            vec![transpose(0)]
        } else {
            parallel::map_collect(active.len(), transpose)
        };
        let mut constant = F128::ZERO;
        let mut weights = vec![Vec::new(); program.components.len()];
        for ((c, _, _), (component_weights, affine)) in active.into_iter().zip(transposes) {
            let factor =
                if let Some(shared) = shared.filter(|p| p.pooled_layer(index) && p.first() == c) {
                    shared.active_weight(&mu, &point, F128::ONE)
                } else {
                    active_weight(&mu, &point, statement.counts[c] as usize, F128::ONE)
                };
            constant += affine * factor;
            weights[c] = component_weights;
        }
        drop(transpose_span);
        claim = Claim {
            value: values[0] + beta * (values[1] + beta * values[2]) + constant,
            mu,
            point,
            weights,
        };
        if let Some(output) = output {
            activate(&mut claim, output, beta * beta * beta);
        }
        if let Some(shared) = shared.filter(|p| index + 1 == p.depth) {
            let core = execution.shared.as_ref().unwrap();
            let weights = core
                .transpose(index, &wire, [F128::ONE, beta, beta * beta])
                .0;
            claim = core.join(ps, shared, claim, &components, weights);
        }
    }
    let (weights, constant) =
        initial_weights_shared(program, &statement.counts, &claim, F128::ONE, shared);
    let mut first = crate::witness_claim::WitnessClaim::boolean(
        Claim {
            value: claim.value + constant,
            mu: claim.mu,
            point: claim.point.clone(),
            weights,
        },
        &statement.counts,
        F128::ONE,
    );
    if let Some(shared) = shared {
        for member in &shared.members {
            first.instances[member.component] =
                shared.instance_weight(member, &claim.mu, &claim.point, F128::ONE);
        }
    }
    let mut openings = vec![super::binding::Pending::new(first)];
    openings.extend(boundaries);
    openings
}

pub fn prove(
    ps: &mut ProverState,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    execution: &mut Execution,
) -> SliceClaim {
    let claims = reduce(ps, program, statement, layout, execution);
    super::binding::prove(ps, execution, claims, layout)
}
