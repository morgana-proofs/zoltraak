//! Prove an execution from its compact word table under a prepared tiled key.
use crate::Result;
mod chi;
mod cubic;
mod fold;
mod layer;
mod open;
mod pack;
pub use pack::pack_frames;
pub(crate) use pack::{KeccakInputBlocks, pack_recursive_frames};
mod poly;
mod prefix;
mod tables;
mod tiles;
use super::{shape::Shape, tiling::LocalPoint, *};
use crate::transcript::grinding_bits;
pub(super) use fold::FoldMatrices;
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
        self.prove_words(st, header, std::borrow::Cow::Borrowed(words))
    }

    /// Transfers the packed witness buffer directly to the commitment and opening.
    pub fn prove_owned(&self, st: &Statement, header: &Header, words: Vec<u64>) -> Result<Proof> {
        self.prove_words(st, header, std::borrow::Cow::Owned(words))
    }

    fn prove_words(
        &self,
        st: &Statement,
        header: &Header,
        words: std::borrow::Cow<'_, [u64]>,
    ) -> Result<Proof> {
        let s = match Shape::new(self, st, header) {
            std::ops::ControlFlow::Continue(shape) => shape,
            std::ops::ControlFlow::Break(detail) => {
                return Err(crate::Error::must_not_happen(crate::ErrorPath::Proving, detail));
            }
        };
        let n = 1 << header.word_bits;
        let live = words.len();
        if live > n {
            return Err(crate::Error::must_not_happen(crate::ErrorPath::Proving, "tiled witness exceeds word table"));
        };
        let parts = tracing::info_span!("Tiled scatter and linear maps")
            .in_scope(|| tables::scatter(&s, &words));
        let rate = st.log_inv_rate as usize;
        // WHIR commits whole lanes. Every subsequent lane is implicitly zero.
        let written = stack_words(live, s.stack);
        let mut stack = match words {
            std::borrow::Cow::Owned(buf) => buf,
            std::borrow::Cow::Borrowed(slice) => {
                let mut buf = Vec::with_capacity(written);
                buf.extend_from_slice(slice);
                buf
            }
        };
        stack.resize(written, 0);
        let stack: Vec<_> = stack.into_iter().map(F64).collect();
        let (commitment, committed) = tracing::info_span!("Tiled commitment")
            .in_scope(|| pcs::whir::commit(&stack, s.stack, rate));
        let mut ps = ProverState::new(self.id.words(), header.digest(st).words());
        ps.add_root(&commitment.root);
        let ood = pcs::ood::ood_sample(&mut ps, &stack, s.stack);
        let prefix = tracing::info_span!("Tiled paired Keccak rounds 11 through 1")
            .in_scope(|| prefix::prove(&mut ps, &s, &parts));
        let (ops, y, z, endpoints) = tracing::info_span!("Tiled common quadratic layer")
            .in_scope(|| layer::prove(&mut ps, &s, &parts, prefix));
        let r = tracing::info_span!("Tiled universal contraction")
            .in_scope(|| open::universal(&mut ps, &s, &parts, &ops, &y, &z));
        drop(parts);
        let ring = tracing::info_span!("Initial tiling")
            .in_scope(|| tiles::claims(&mut ps, &s, &stack[..live], &r, endpoints.as_ref()));
        let config = leanvm_verifier::derive_config(s.stack, rate).unwrap();
        tracing::info_span!("Tiled PCS opening").in_scope(|| {
            pcs::stack_open::open_batch_mixed_whir_stacked(
                &mut ps,
                s.stack,
                stack,
                committed,
                &config,
                &[ood],
                &ring,
            )
        });
        let mut proof = ps.into_proof();
        let lanes = written >> (s.stack - leanvm_verifier::INITIAL_FOLDING_FACTOR);
        proof.push(u8::try_from(lanes).expect("WHIR level zero has 64 lanes"));
        Ok(proof)
    }
}

fn stack_words(live: usize, stack_log: usize) -> usize {
    let lane = 1 << (stack_log - leanvm_verifier::INITIAL_FOLDING_FACTOR);
    live.max(1).next_multiple_of(lane)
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
