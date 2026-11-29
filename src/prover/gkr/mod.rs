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
pub mod kernels;
mod layer;
mod linear_plan;
mod open;
pub mod operands;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
))]
mod products_gfni;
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
    BooleanClaim, active_weight, initial_weights, needs_boundary_opening, residual_weights,
};
use crate::claims::SliceClaim;
use crate::description::Layout;
use crate::{Program, Statement};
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

pub struct TailMessage {
    pub values: (F128, F128),
    pub quad: Option<Quad>,
}

/// Each component may retain arbitrary state and replace the packed sumcheck responses.
pub trait QuadraticLayerProver {
    /// A public zero extension can omit every arithmetic pass until its real layer.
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

// Copied from experimental prover.rs::local_round, for A*B + kappa*C.
fn local_round(tables: &[[F128; 4]], kappa: F128) -> [F128; 4] {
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

fn component_span(keccak: bool) -> tracing::Span {
    if keccak {
        tracing::info_span!("Keccak IOP")
    } else {
        tracing::info_span!("Control IOP")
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
    *tables = tables
        .as_chunks::<2>()
        .0
        .iter()
        .map(|[lo, hi]| std::array::from_fn(|k| interp(lo[k], hi[k], r)))
        .collect();
}

pub fn prove(
    ps: &mut ProverState,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    execution: &mut Execution,
) -> Vec<SliceClaim> {
    execution.prepare(program, layout);
    let y = crate::verifier::gkr::instance_vars(layout);
    ps.grind(crate::transcript::grinding_bits(
        (layout.x + y + layout.z) as u128,
    ));
    let instance = ps.sample_vec(y);
    let local = ps.sample_vec(layout.x + layout.z);
    let wire = eq_table(&local[..layout.x]);
    let components = eq_table(&local[layout.x..]);
    let inputs = execution
        .components
        .iter()
        .map(|state| state.prover.inputs())
        .collect::<Vec<_>>();
    let keccak = execution
        .components
        .iter()
        .map(|s| s.prover.is_keccak())
        .collect::<Vec<_>>();
    let mu = eq_table(&instance[..4]).try_into().unwrap();
    let point = instance[4..].to_vec();
    let (weights, boundary_weights, constant) = residual_weights(
        program,
        &statement.counts,
        &wire,
        &components,
        &mu,
        &point,
        F128::ONE,
    );
    let boundary = needs_boundary_opening(program).then(|| {
        let mut claim = Claim {
            value: F128::ZERO,
            mu,
            point: point.clone(),
            weights: boundary_weights,
        };
        let prepared =
            tracing::info_span!("Boolean openings").in_scope(|| open::prepare(&inputs, &claim));
        claim.value = prepared.value(&claim.mu);
        ps.add_scalar(claim.value);
        (claim, prepared)
    });
    let mut claim = Claim {
        value: boundary.as_ref().map_or(F128::ZERO, |(c, _)| c.value) + constant,
        mu,
        point,
        weights,
    };
    for index in (0..layout.depth).rev() {
        let _span = tracing::info_span!("Boolean layer", index).entered();
        let mut providers = execution
            .components
            .iter_mut()
            .map(|state| state.prover.layer(index))
            .collect::<Vec<_>>();
        let mut product = [F128::ZERO; 47];
        for (c, (provider, weights)) in providers.iter_mut().zip(&claim.weights).enumerate() {
            let p = component_span(keccak[c]).in_scope(|| provider.product(weights, &claim.point));
            for (out, p) in product.iter_mut().zip(p) {
                *out += p;
            }
        }
        ps.add_scalars(&product);
        let bits = crate::transcript::grinding_bits(46);
        let s = ps.grind_sample(bits, |s| s.to_limbs()[1] != 0);
        let field = tracing::info_span!("Power basis")
            .in_scope(|| Arc::new(PowerField::new(s).expect("the donor's full-degree challenge")));
        let kappa: F128 = donor::__generic::mu_at(s).iter().sum();
        let mut value = poly_eval(&product, s);
        let mut sums = vec![F128::ZERO; TERNARY];
        for (c, provider) in providers.iter_mut().enumerate() {
            let values = component_span(keccak[c]).in_scope(|| provider.skip(field.clone(), s));
            for (sum, value) in sums.iter_mut().zip(values) {
                *sum += value;
            }
        }
        let mut point = Vec::with_capacity(claim.point.len());
        for i in 0..SKIP {
            let later = eq_table(&claim.point[i + 1..SKIP]);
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
        let TailMessage {
            mut values,
            mut quad,
        } = combine(providers.iter_mut().enumerate().map(|(c, provider)| {
            component_span(keccak[c]).in_scope(|| provider.start_tail(&point))
        }));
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
            let message = combine(providers.iter_mut().enumerate().map(|(c, provider)| {
                component_span(keccak[c]).in_scope(|| provider.bind_tail(&bound, later))
            }));
            values = message.values;
            quad = message.quad;
            bound.clear();
        }
        let local_span = tracing::info_span!("Local").entered();
        let mut tables = providers
            .iter()
            .zip(&claim.weights)
            .enumerate()
            .map(|(component, (provider, weights))| {
                if provider.is_zero() {
                    return None;
                }
                let [a, b, c] = component_span(keccak[component]).in_scope(|| provider.terminal());
                Some(
                    a.into_iter()
                        .zip(b)
                        .zip(c)
                        .enumerate()
                        .map(|(j, ((a, b), c))| {
                            [weights.get(j).copied().unwrap_or(F128::ZERO), a, b, c]
                        })
                        .collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>();
        let mut local = Vec::with_capacity(layout.x + layout.z);
        for _ in 0..layout.x {
            let mut coefficients = [F128::ZERO; 4];
            for (c, (provider, table)) in providers.iter_mut().zip(&mut tables).enumerate() {
                let Some(table) = table else {
                    continue;
                };
                if table.len() % 2 == 1 {
                    table.push([F128::ZERO; 4]);
                }
                let response =
                    component_span(keccak[c]).in_scope(|| provider.local_response(table, kappa));
                for (out, value) in coefficients.iter_mut().zip(response) {
                    *out += value;
                }
            }
            let r = bind(ps, &coefficients, false, &mut local);
            for table in tables.iter_mut().flatten() {
                fold_local(table, r);
            }
        }
        let wire = eq_table(&local);
        let mut table = tables
            .into_iter()
            .enumerate()
            .map(|(c, table)| {
                table.map_or_else(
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
                    |table| table[0],
                )
            })
            .collect::<Vec<_>>();
        for _ in 0..layout.z {
            if table.len() % 2 == 1 {
                table.push([F128::ZERO; 4]);
            }
            let r = bind(ps, &local_round(&table, kappa), false, &mut local);
            fold_local(&mut table, r);
        }
        drop(local_span);
        let values = [table[0][1], table[0][2], table[0][3]];
        ps.add_scalars(&values);
        ps.grind(crate::transcript::grinding_bits(2));
        let beta = ps.sample();
        let mu = donor::__generic::mu_at(s);
        let wire = eq_table(&local[..layout.x]);
        let components = eq_table(&local[layout.x..]);
        let transpose_span = tracing::info_span!("Transpose").entered();
        let mut constant = F128::ZERO;
        let weights = components
            .iter()
            .take(program.components.len())
            .enumerate()
            .map(|(c, &scale)| {
                let (weights, affine) = component_span(keccak[c]).in_scope(|| {
                    execution.compiled.component(c).transpose(
                        index,
                        &wire,
                        [scale, scale * beta, scale * beta * beta],
                    )
                });
                constant +=
                    affine * active_weight(&mu, &point, statement.counts[c] as usize, F128::ONE);
                weights
            })
            .collect();
        drop(transpose_span);
        claim = Claim {
            value: values[0] + beta * (values[1] + beta * values[2]) + constant,
            mu,
            point,
            weights,
        };
    }
    let (weights, constant) = initial_weights(program, &statement.counts, &claim, F128::ONE);
    claim.weights = weights;
    claim.value += constant;
    let opening_span = tracing::info_span!("Boolean openings").entered();
    let mut openings = vec![open::prove(ps, &inputs, &claim, layout)];
    if let Some((claim, prepared)) = boundary {
        openings.push(open::prove_prepared(ps, prepared, &claim, layout));
    }
    drop(opening_span);
    openings
}
