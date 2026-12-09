//! Authenticate the compact witness. A single quadratic sumcheck combines the
//! universal contraction and both Keccak endpoints. Its six low coordinates
//! select the 64 bit slices of a word; ring switching and WHIR discharge them.
use super::Verification;
use std::ops::ControlFlow::Continue;
use super::{
    keccak,
    protocol::{Scalar, Transcript, WordSlices},
    shape::Shape,
    sumcheck,
    tiling::LocalPoint,
    trace::{ChildTrace, TileEvaluation},
};

#[cfg_attr(
    feature = "profile-verifier",
    tracing::instrument(name = "Verify tiling and bit slices", skip_all)
)]
pub(super) fn reduce<T: Transcript>(
    t: &mut T,
    s: &Shape,
    r: &LocalPoint<T::F>,
    p: T::F,
    endpoints: Option<[keccak::Opening<T::F>; 2]>,
    mut trace: Option<&mut ChildTrace<T::F>>,
) -> Verification<WordSlices<T::F>> {
    let width = usize::from(s.header.word_bits);
    let extra = endpoints
        .into_iter()
        .flatten()
        .map(|(r, v)| (r, v, t.sample()))
        .collect::<Vec<_>>();
    if s.header.tiles.is_empty() {
        t.check_equal(p, T::F::ZERO, "empty initial tiling")?;
    }
    if !extra.is_empty() && !s.header.tiles.iter().any(|tile| s.tile_is_bit(tile)) {
        for (_, value, _) in &extra {
            t.check_equal(*value, T::F::ZERO, "empty Keccak bit witness")?;
        }
    }
    let target = p + extra.iter().map(|(_, v, w)| *v * *w).sum::<T::F>();
    let open = sumcheck::verify(t, target, width + 6, 2)?;
    let v = t.next_scalar()?;
    let mut record = |kind, p: &LocalPoint<T::F>, value| {
        if let Some(trace) = trace.as_deref_mut() {
            trace.tiling.push(TileEvaluation {
                kind,
                axes: [p.a.clone(), p.y.clone(), p.z.clone(), open.point.clone()],
                value,
            });
        }
    };
    let (low, words) = open.point.split_at(6);
    let mut weight = s.initial(r, &open.point, false);
    record(0, r, weight);
    for (i, (q, _, mix)) in extra.iter().enumerate() {
        let value = s.initial(q, &open.point, true);
        record(i + 1, q, value);
        weight += *mix * value;
    }
    t.check_equal(open.value, weight * v, "initial tiling")?;
    let slices = t.next_scalars(64)?;
    t.check_equal(
        T::F::dot(&T::F::eq_kernel(low), &slices),
        v,
        "tiled bit slices",
    )?;
    Continue(WordSlices {
        point: words.to_vec(),
        values: slices,
    })
}
