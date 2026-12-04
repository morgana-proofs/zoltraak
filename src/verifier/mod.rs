//! Morglir tiled RCS, revision 0.2. One commitment to compact words and one
//! deferred functional of the fixed eight-channel program tensor.
//!
//! Build a [`Verifier`] once per program. [`Verifier::verify`] makes the
//! final decision. [`Verifier::verify_core`] exposes the obligation for
//! callers that accumulate it with [`Verifier::fold`].
//!
//! A callable Keccak-f receives 25 input and 25 expected output lanes.
//! Each call additionally commits its private 25-lane state after twelve rounds.
//! Both halves reduce through one twelve-level packed chi GKR. Their base
//! round shares challenges with ordinary Boolean and native R1CS and the
//! tuple-product frontier. The initial tiling authenticates the endpoints
//! with the other witness claim in one bit-view ringswitch and WHIR opening.
mod keccak;
mod program;
#[cfg(feature = "prover")]
pub(crate) mod prover;
#[cfg(feature = "prover")]
pub use prover::pack_frames;
pub(crate) mod product;
mod quadratic;
mod rmfe;
mod shape;
mod sumcheck;
mod tensor;
mod tiling;

use crate::{
    Digest, E, Proof, Result, Statement,
    error::require,
    transcript::{ONE, ProofTranscript, ZERO, dot, eq_eval, eq_index, eq_kernel, grinding_bits},
};
use shape::Shape;
pub use shape::{
    BooleanBackend, Channel, Component, Entry, Header, Interval, Profile, Program, Tile, View,
};
pub use tensor::{Accumulator, TemplateClaim};
use tiling::LocalPoint;
pub struct Verifier {
    program: Program,
    id: Digest,
    fixed: Vec<Entry>,
    #[cfg(feature = "prover")]
    maps: std::sync::OnceLock<prover::PreparedMaps>,
}
fn query(t: &mut ProofTranscript, n: usize) -> Result<Vec<E>> {
    t.grind_check(grinding_bits(n as u128))?;
    Ok(t.samples(n))
}
impl Verifier {
    pub fn new(program: Program) -> Result<Self> {
        program.validate()?;
        let id = program.identity()?;
        let fixed = program
            .components
            .iter()
            .position(|c| c.keccak)
            .map(keccak::fixed_entries)
            .unwrap_or_default();
        Ok(Self {
            program,
            id,
            fixed,
            #[cfg(feature = "prover")]
            maps: Default::default(),
        })
    }
    fn entries(&self) -> impl Iterator<Item = &Entry> {
        self.program.tensor.iter().chain(&self.fixed)
    }
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn program_id(&self) -> Digest {
        self.id
    }
    pub fn verify(&self, statement: &Statement, header: &Header, proof: &Proof) -> Result<()> {
        self.decide_fresh(&self.verify_core(statement, header, proof)?)
    }
    pub fn verify_core(
        &self,
        statement: &Statement,
        header: &Header,
        proof: &Proof,
    ) -> Result<TemplateClaim> {
        let s = Shape::new(self, statement, header)?;
        let mut t = ProofTranscript::new(proof, self.id, header.digest(statement), true);
        let root = Digest::from_halves(t.next_scalar()?, t.next_scalar()?);
        let ood = leanvm_verifier::read_ood(&mut t, s.stack, leanvm_verifier::OOD_GRINDING_BITS)?;
        let prefix = keccak::read(&mut t, &s)?;
        let quadratic::Reduction {
            operands,
            y,
            z0,
            value,
            endpoints,
        } = quadratic::reduce(&mut t, &s, prefix)?;
        let linear = sumcheck::verify(&mut t, value, 1 + s.x() + s.z(), 2)?;
        let mut u = linear.point;
        let z = u.split_off(1 + s.x());
        let m = t.next_scalar()?;
        let p = t.next_scalar()?;
        let support = s.support(&y, &z);
        require(
            linear.value == m * ((ONE + u[0]) * p + u[0] * eq_index(&u[1..], 0) * support),
            "tiled universal affine contraction",
        )?;
        let logical = LocalPoint {
            a: u[1..].to_vec(),
            y,
            z: z.clone(),
        };
        let claim = TemplateClaim {
            identity: self.id,
            operands,
            u,
            z0,
            z,
            value: m,
        };
        close(&mut t, &s, root, ood, &logical, p, endpoints)?;
        t.finish()?;
        Ok(claim)
    }
}
#[cfg_attr(
    feature = "profile-verifier",
    tracing::instrument(name = "Verify tiling and PCS", skip_all)
)]
fn close(
    t: &mut ProofTranscript,
    s: &Shape,
    root: Digest,
    ood: leanvm_verifier::StackClaim<'static>,
    r: &LocalPoint,
    p: E,
    endpoints: Option<[keccak::Opening; 2]>,
) -> Result<()> {
    let views = [View::Word, View::Bit].map(|v| s.header.tiles.iter().any(|tile| tile.view == v));
    let width = usize::from(s.header.word_bits);
    let word = if views == [true, true] {
        t.next_scalar()?
    } else if views[0] {
        p
    } else {
        ZERO
    };
    if views == [false, false] {
        require(p == ZERO, "empty initial tiling")?;
    }
    let mut claims: Vec<leanvm_verifier::StackClaim> = vec![];
    let extra = endpoints
        .into_iter()
        .flatten()
        .map(|(r, v)| (r, v, t.sample()))
        .collect::<Vec<_>>();
    if !views[1] {
        require(
            extra.iter().all(|(_, v, _)| *v == ZERO),
            "empty Keccak bit witness",
        )?;
    }
    let mut bit = None;
    for (view, exists, target) in [
        (View::Word, views[0], word),
        (View::Bit, views[1], p + word),
    ] {
        if !exists {
            continue;
        }
        let extra = if view == View::Bit { &extra[..] } else { &[] };
        let target = target + E::sum(extra.iter().map(|(_, v, w)| *v * *w));
        let open = sumcheck::verify(t, target, width + 6 * usize::from(view == View::Bit), 2)?;
        let v = t.next_scalar()?;
        require(
            open.value
                == (s.initial(view, r, &open.point)
                    + E::sum(
                        extra
                            .iter()
                            .map(|(r, _, w)| *w * s.initial(view, r, &open.point)),
                    ))
                    * v,
            "initial tiling",
        )?;
        if view == View::Word {
            claims.push((
                Box::new(move |x| eq_eval(&x[..width], &open.point) * eq_index(&x[width..], 0)),
                v,
            ));
        } else {
            let slices = t.next_scalars(64)?;
            require(
                dot(&eq_kernel(&open.point[..6]), &slices) == v,
                "tiled bit slices",
            )?;
            bit = Some((open.point[6..].to_vec(), slices));
        }
    }
    #[cfg(feature = "profile-verifier")]
    let _pcs = tracing::info_span!("Verify mixed WHIR opening").entered();
    if let Some((point, slices)) = bit {
        // WHIR gives the first batching power to the ring-switched weight.
        let (target, weight) = leanvm_verifier::ring_switch::ring_switch(point, &slices, t)?;
        claims.insert(
            0,
            (
                Box::new(move |x| weight(&x[..width]) * eq_index(&x[width..], 0)),
                target,
            ),
        );
    } else {
        // The mixed opener samples its map even for a word-only batch.
        t.grind_check(leanvm_verifier::BATCH_GRINDING_BITS)?;
        t.samples(16);
    }
    claims.push(ood);
    leanvm_verifier::verify_stacked_opening(
        t,
        root,
        s.stack,
        s.statement.log_inv_rate as usize,
        &claims,
    )?;
    Ok(())
}
