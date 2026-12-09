//! Batched final product layer and native/Boolean sumchecks. In each shared
//! coordinate every active polynomial is fixed before a challenge is drawn.
use super::Verification;
use std::ops::ControlFlow::Continue;
use super::{
    protocol::{Scalar, Transcript},
    shape::{BooleanBackend, Shape},
    tensor::Operands,
    tiling::LocalPoint,
};
use crate::{
    E,
    transcript::grinding_bits,
    verifier::{product, rmfe},
};
use leanvm_verifier::keccak::PRODUCT_BITS;

pub(super) fn fingerprint_degree(s: &Shape) -> u128 {
    let public = [
        1 + s.statement.initial_ram.len() + s.statement.read_once.len(),
        s.statement.initial_ram.len(),
    ];
    (0..2)
        .map(|i| {
            s.program
                .components
                .iter()
                .zip(&s.statement.counts)
                .fold(public[i] as u128, |a, (c, &n)| {
                    a + u128::from(c.slots[i]) * u128::from(n)
                })
        })
        .max()
        .unwrap()
}
/// The two children of the final product gate vary along a private slot bit.
struct Frontier<F> {
    point: Vec<F>,
    beta: F,
    gamma: Vec<F>,
    mix: F,
    value: F,
}
fn frontier<T: Transcript>(t: &mut T, s: &Shape) -> Verification<Frontier<T::F>> {
    t.grind_check(grinding_bits(fingerprint_degree(s)))?;
    let gamma = t.samples(s.program.tuple_words as usize);
    let beta = t.sample();
    let roots = [t.next_scalar()?, t.next_scalar()?];
    let external = product::boundary_products(
        s.program.entry as usize,
        s.statement,
        &s.header.final_times,
        &gamma,
        beta,
    );
    t.check_equal(
        roots[0] * external[0],
        roots[1] * external[1],
        "tiled permutation boundary",
    )?;
    let parents = product::verify_tree(t, s.y() + s.z() + s.slot_bits.saturating_sub(1), roots)?;
    let mix = t.sample();
    Continue(Frontier {
        point: parents[0].point.clone(),
        gamma,
        beta,
        mix,
        value: parents[0].value + mix * parents[1].value,
    })
}
/// High instance, component, then row. The product tree can finish its
/// private slot coordinates before the two gate checks finish their rows.
pub(super) struct Schedule<F> {
    pub points: [Vec<F>; 3],
    widths: [usize; 3],
    gate: usize,
    slot: usize,
}
impl<F> Schedule<F> {
    pub fn new(s: &Shape, low: usize) -> Self {
        let slot = s.slot_bits.saturating_sub(1);
        Self {
            points: std::array::from_fn(|_| Vec::new()),
            widths: [s.y() - low, s.z(), s.a().max(slot)],
            gate: s.a(),
            slot,
        }
    }
    pub fn axis(&self) -> usize {
        (0..3)
            .find(|&i| self.points[i].len() < self.widths[i])
            .unwrap_or(3)
    }
    pub fn active(&self) -> [bool; 3] {
        match self.axis() {
            0 | 1 => [true; 3],
            2 => [self.gate, self.gate, self.slot].map(|width| self.points[2].len() < width),
            _ => [false; 3],
        }
    }
    pub fn push(&mut self, r: F) {
        let axis = self.axis();
        if axis < 3 {
            self.points[axis].push(r);
        }
    }
}
fn polynomial<T: Transcript>(t: &mut T, claim: T::F, degree: usize) -> Verification<Vec<T::F>> {
    let c = t.next_scalar()?;
    let tail = t.next_scalars(degree - 1)?;
    Continue([vec![c, claim + tail.iter().copied().sum::<T::F>()], tail].concat())
}
fn shared<T: Transcript>(
    t: &mut T,
    n: usize,
    values: &mut [T::F; 3],
    degrees: [usize; 3],
) -> Verification<Vec<T::F>> {
    let mut point = Vec::with_capacity(n);
    for _ in 0..n {
        let polys = [
            polynomial(t, values[0], degrees[0])?,
            polynomial(t, values[1], degrees[1])?,
            polynomial(t, values[2], degrees[2])?,
        ];
        t.grind_check(grinding_bits(*degrees.iter().max().unwrap() as u128))?;
        let r = t.sample();
        point.push(r);
        for (p, v) in polys.iter().zip(&mut *values) {
            *v = T::F::poly_eval(p, r);
        }
    }
    Continue(point)
}
struct Common<F> {
    schedule: Schedule<F>,
    claims: [F; 3],
}
impl<F: Scalar> Common<F> {
    fn round<T: Transcript<F = F>>(
        &mut self,
        t: &mut T,
        k: Option<(crate::verifier::keccak::LayerAxis, F, Option<F>)>,
    ) -> Verification<(F, F)> {
        let active = self.schedule.active();
        let mut polys = [vec![], vec![], vec![]];
        for i in 0..3 {
            if active[i] {
                polys[i] = polynomial(t, self.claims[i], 3)?;
            }
        }
        let (r, value) = if let Some((axis, claim, eq)) = k {
            super::keccak::challenge(t, axis, claim, eq)?
        } else {
            t.grind_check(grinding_bits(3))?;
            (t.sample(), T::F::ZERO)
        };
        for i in 0..3 {
            if active[i] {
                self.claims[i] = T::F::poly_eval(&polys[i], r);
            }
        }
        self.schedule.push(r);
        Continue((r, value))
    }
    fn with_keccak<T: Transcript<F = F>>(
        &mut self,
        t: &mut T,
        axis: crate::verifier::keccak::LayerAxis,
        claim: F,
        eq: Option<F>,
    ) -> Verification<(F, F)> {
        use crate::verifier::keccak::LayerAxis;
        if matches!(axis, LayerAxis::Pack(0)) {
            return super::keccak::challenge(t, axis, claim, eq);
        }
        if matches!(axis, LayerAxis::Local) {
            while self.schedule.axis() < 2 {
                self.round(t, None)?;
            }
        }
        self.round(t, Some((axis, claim, eq)))
    }
}
fn abc<T: Transcript>(t: &mut T, c: T::F, eq: T::F, k: T::F) -> Verification<[T::F; 3]> {
    let v = [t.next_scalar()?, t.next_scalar()?, t.next_scalar()?];
    t.check_equal(c, eq * (v[0] * v[1] + k * v[2]), "tiled quadratic terminal")?;
    Continue(v)
}
pub(super) struct Reduction<F = E> {
    pub operands: Operands<F>,
    pub y: Vec<F>,
    pub z0: Vec<F>,
    pub value: F,
    pub endpoints: Option<[super::keccak::Opening<F>; 2]>,
}
#[cfg_attr(
    feature = "profile-verifier",
    tracing::instrument(name = "Verify common quadratic layer", skip_all)
)]
pub(super) fn reduce<T: Transcript>(
    t: &mut T,
    s: &Shape,
    prefix: Option<super::keccak::Prefix<T::F>>,
    projections: &mut super::round_matrix::Projections<T>,
) -> Verification<Reduction<T::F>> {
    let tau = LocalPoint::from_rounds(super::query(t, s.a() + s.y() + s.z())?, s.a(), s.y());
    let q = LocalPoint::from_rounds(super::query(t, s.a() + s.y() + s.z())?, s.a(), s.y());
    let rmfe = s.program.profile.boolean == BooleanBackend::Rmfe16;
    let low = if rmfe { 4 } else { 0 };
    let (bit_start, mu, kappa) = if rmfe {
        let coeff = t.next_scalars(PRODUCT_BITS)?;
        let qmu = T::F::eq_kernel(&q.y[..4]).try_into().unwrap();
        t.check_equal(
            T::F::dot(&rmfe::projection_weights(&qmu), &coeff),
            T::F::ZERO,
            "tiled RMFE zero projection",
        )?;
        t.grind_check(grinding_bits(rmfe::PROJECTION_DEGREE))?;
        let xi = t.sample();
        let next = rmfe::embedding_weights(xi);
        (
            T::F::poly_eval(&coeff, xi),
            next,
            next.into_iter().sum::<T::F>(),
        )
    } else {
        (T::F::ZERO, [T::F::ZERO; 16], T::F::ONE)
    };
    let f = frontier(t, s)?;
    let mut common = Common {
        schedule: Schedule::new(s, low),
        claims: [T::F::ZERO, bit_start, f.value],
    };
    let endpoints = if let Some(k) = prefix {
        if !rmfe {
            for _ in 0..s.y().min(4) {
                common.round(t, None)?;
            }
        }
        Some(super::keccak::base(
            t,
            s,
            k,
            projections,
            |t, axis, v, eq| common.with_keccak(t, axis, v, eq),
        )?)
    } else {
        None
    };
    while common.schedule.axis() < 3 {
        common.round(t, None)?;
    }
    let [high, z, rows] = common.schedule.points;
    let an = &rows[..s.a()];
    let mut slot = rows[..s.slot_bits.saturating_sub(1)].to_vec();
    let [nvalue, bvalue, pvalue] = common.claims;
    let b_eq =
        T::F::eq_eval(&q.a, an) * T::F::eq_eval(&q.y[low..], &high) * T::F::eq_eval(&q.z, &z);
    let bit = abc(t, bvalue, b_eq, kappa)?;
    let mut bit_scale = [T::F::ONE; 3];
    let (y, nvalue, pvalue, bit_value) = if rmfe {
        bit_scale = std::array::from_fn(|_| t.sample());
        let mut pending = [nvalue, T::F::dot(&bit_scale, &bit), pvalue];
        let lowpoint = shared(t, 4, &mut pending, [3, 2, 3])?;
        let merged = t.next_scalar()?;
        t.check_equal(
            pending[1],
            T::F::multilinear_eval(&mu, &lowpoint) * merged,
            "tiled RMFE ordinary-point normalization",
        )?;
        (
            [lowpoint, high].concat(),
            pending[0],
            pending[2],
            Some(merged),
        )
    } else {
        (high, nvalue, pvalue, None)
    };
    let native = abc(
        t,
        nvalue,
        T::F::eq_eval(&tau.a, an) * T::F::eq_eval(&tau.y, &y) * T::F::eq_eval(&tau.z, &z),
        T::F::ONE,
    )?;
    let left = [t.next_scalar()?, t.next_scalar()?];
    let right = [t.next_scalar()?, t.next_scalar()?];
    let parent = [&y[..], &z, &slot].concat();
    t.check_equal(
        pvalue,
        T::F::eq_eval(&parent, &f.point) * (left[0] * left[1] + f.mix * right[0] * right[1]),
        "tiled permutation frontier",
    )?;
    let child = t.sample();
    slot.insert(0, child);
    let lr = [left, right].map(|c| c[0] + child * (c[0] + c[1]));
    let mut scales = [T::F::ZERO; 8];
    for w in &mut scales[..3] {
        *w = t.sample();
    }
    let mut value = T::F::dot(&scales[..3], &native);
    if let Some(merged) = bit_value {
        let alpha = t.sample();
        value += alpha * merged;
        for (s, w) in scales[3..6].iter_mut().zip(bit_scale) {
            *s = alpha * w;
        }
    } else {
        for w in &mut scales[3..6] {
            *w = t.sample();
        }
        value += T::F::dot(&scales[3..6], &bit);
    }
    for i in 0..2 {
        scales[6 + i] = t.sample();
        value += scales[6 + i]
            * (lr[i] + T::F::ONE + (T::F::ONE + f.beta) * s.active_slots(&slot, &y, &z, i));
    }
    Continue(Reduction {
        operands: Operands {
            native: an.to_vec(),
            boolean: an.to_vec(),
            slot,
            gamma: f.gamma,
            scales,
        },
        y,
        z0: z,
        value,
        endpoints,
    })
}
