//! Prove an execution from its compact word table under a prepared tiled key.
mod chi;
mod cubic;
mod fold;
mod layer;
mod open;
mod pack;
pub use pack::pack_frames;
mod poly;
mod prefix;
mod tables;
mod tiles;
use super::{shape::Shape, *};
use crate::transcript::grinding_bits;
use primitives::{
    field::{F64, F128},
    multilinear::eq_table,
    transcript::ProverState,
};
use tables::Part;
pub(super) use tables::PreparedMaps;
fn query(ps: &mut ProverState, n: usize) -> Vec<F128> {
    ps.grind(grinding_bits(n as u128));
    ps.sample_vec(n)
}
fn scalars(v: &[F128]) -> Vec<E> {
    v.iter().copied().map(scalar).collect()
}
impl Verifier {
    pub fn prove(&self, st: &Statement, header: &Header, words: &[u64]) -> Result<Proof> {
        let s = Shape::new(self, st, header)?;
        let n = 1 << header.word_bits;
        shape::ensure(words.len() <= n, "tiled witness exceeds word table")?;
        let parts = tracing::info_span!("Tiled scatter and linear maps")
            .in_scope(|| tables::scatter(&s, words));
        let mut stack: Vec<_> = words.iter().copied().map(F64).collect();
        let rate = st.log_inv_rate as usize;
        let lane = 1 << (s.stack - leanvm_verifier::INITIAL_FOLDING_FACTOR);
        // WHIR commits whole lanes. Every subsequent lane is implicitly zero.
        let written = words.len().max(1).next_multiple_of(lane);
        stack.resize(written, F64::ZERO);
        let (commitment, committed) = tracing::info_span!("Tiled commitment").in_scope(|| {
            pcs::whir::commit(
                &stack,
                s.stack,
                leanvm_verifier::INITIAL_FOLDING_FACTOR,
                rate,
            )
        });
        let mut ps = ProverState::new(self.id.words(), header.digest(st).words());
        ps.add_root(&commitment.root);
        let ood = pcs::ood::ood_sample(&mut ps, &stack, s.stack);
        let prefix = tracing::info_span!("Tiled paired Keccak rounds 11 through 1")
            .in_scope(|| prefix::prove(&mut ps, &s, &parts));
        let (ops, y, z, endpoints) = tracing::info_span!("Tiled common quadratic layer")
            .in_scope(|| layer::prove(&mut ps, &s, &parts, prefix));
        let (r, word) = tracing::info_span!("Tiled universal contraction")
            .in_scope(|| open::universal(&mut ps, &s, &parts, &ops, &y, &z));
        drop(parts);
        let (mut claims, ring) = tracing::info_span!("Initial tiling").in_scope(|| {
            tiles::claims(
                &mut ps,
                &s,
                &stack[..words.len()],
                &r,
                word,
                endpoints.as_ref(),
            )
        });
        claims.push(ood);
        let config = pcs::whir::config_for_rate(s.stack, rate).unwrap();
        tracing::info_span!("Tiled PCS opening").in_scope(|| {
            pcs::stack_open::open_batch_mixed_whir_stacked(
                &mut ps, s.stack, stack, committed, &config, &claims, &ring,
            )
        });
        Ok(ps.into_proof())
    }
}

pub(crate) fn native(x: crate::E) -> F128 {
    F128::new(x.c0, x.c1)
}
pub(crate) fn scalar(x: F128) -> crate::E {
    crate::E::new(x.c0, x.c1)
}
pub(crate) fn native_point(p: &[crate::E]) -> Vec<F128> {
    p.iter().copied().map(native).collect()
}
pub(crate) fn eq_index(p: &[F128], i: usize) -> F128 {
    p.iter().enumerate().fold(F128::ONE, |v, (b, &r)| {
        v * if i >> b & 1 == 1 { r } else { F128::ONE + r }
    })
}
