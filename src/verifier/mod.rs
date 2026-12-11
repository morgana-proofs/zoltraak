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
pub(crate) mod accumulation;
pub use accumulation::{FoldChild, MatrixPair};
#[cfg(feature = "prover")]
mod entries;
mod keccak;
mod matrices;
pub use matrices::Matrices;
mod program;
#[cfg(feature = "prover")]
pub(crate) mod prover;
#[cfg(feature = "prover")]
pub use prover::pack_frames;
pub(crate) mod product;
mod quadratic;
mod rmfe;
pub(crate) mod round_matrix;
pub use round_matrix::RoundMatrixClaim;
pub(crate) mod shape;
mod sumcheck;
mod tensor;
mod tiling;
pub(crate) use tiling::basis_power;
#[cfg(feature = "prover")]
pub(crate) mod whir_trace;

use crate::{
    Digest, E, Proof, Result, Statement,
    error::require,
    transcript::{ONE, ProofTranscript, dot, eq_index, eq_kernel, grinding_bits},
};
use shape::Shape;
pub use shape::{
    BooleanBackend, Channel, Component, Entry, Header, Interval, Profile, Program, ProgramShape,
    SparseProgram, Tile, View,
};
pub use tensor::{Accumulator, TemplateClaim};
use tiling::LocalPoint;
#[derive(Clone, Debug)]
pub struct ChildObligations {
    pub tensor: TemplateClaim,
    pub keccak: Vec<RoundMatrixClaim>,
}
pub struct Verifier {
    program: Program,
    id: Digest,
    #[cfg(feature = "prover")]
    entries: std::sync::OnceLock<Vec<Entry>>,
    #[cfg(feature = "prover")]
    maps: std::sync::OnceLock<prover::PreparedMaps>,
    #[cfg(feature = "prover")]
    fold_matrices: std::sync::OnceLock<prover::FoldMatrices>,
}
fn query(t: &mut ProofTranscript, n: usize) -> Result<Vec<E>> {
    t.grind_check(grinding_bits(n as u128))?;
    Ok(t.samples(n))
}
impl Verifier {
    pub fn new(program: Program) -> Result<Self> {
        program.validate()?;
        let id = program.identity()?;
        Ok(Self {
            program,
            id,
            #[cfg(feature = "prover")]
            entries: Default::default(),
            #[cfg(feature = "prover")]
            maps: Default::default(),
            #[cfg(feature = "prover")]
            fold_matrices: Default::default(),
        })
    }
    #[cfg(feature = "prover")]
    fn entry_slice(&self) -> &[Entry] {
        self.entries.get_or_init(|| entries::expand(&self.program))
    }
    #[cfg(feature = "prover")]
    fn entries(&self) -> impl Iterator<Item = &Entry> {
        self.entry_slice().iter()
    }
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn program_id(&self) -> Digest {
        self.id
    }
    /// The key's fixed tensor on (channel, low row bits, high row bits, affine source, component).
    pub fn tensor_description(
        &self,
    ) -> (
        &crate::recursive_tensor::Description,
        crate::recursive_tensor::NodeId,
    ) {
        self.program.matrices.description()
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
        Ok(self
            .reduce_child(statement, header, proof, None, None)?
            .0
            .tensor)
    }
    /// Recovers the twelve round-matrix evaluations for an honest child's advice.
    pub fn child_obligations(
        &self,
        statement: &Statement,
        header: &Header,
        proof: &Proof,
    ) -> Result<ChildObligations> {
        Ok(self.reduce_child(statement, header, proof, None, None)?.0)
    }
    /// Verifies the proof conditional on T and the returned K obligations.
    pub fn defer_child(
        &self,
        statement: &Statement,
        header: &Header,
        proof: &Proof,
        advice: &[E],
    ) -> Result<ChildObligations> {
        Ok(self
            .reduce_child(statement, header, proof, Some(advice), None)?
            .0)
    }
    #[cfg(feature = "prover")]
    pub(crate) fn trace_child(
        &self,
        statement: &Statement,
        header: &Header,
        proof: &Proof,
        trace: &mut round_matrix::ChildTrace,
    ) -> Result<ChildObligations> {
        let (checked, read) = self.reduce_child(statement, header, proof, None, None)?;
        let advice = checked.keccak.iter().map(|q| q.value).collect::<Vec<_>>();
        self.reduce_child(
            statement,
            header,
            proof,
            Some(&advice),
            Some((&read.scalars, trace)),
        )?;
        trace.read = read;
        Ok(checked)
    }
    fn reduce_child(
        &self,
        statement: &Statement,
        header: &Header,
        proof: &Proof,
        advice: Option<&[E]>,
        trace: Option<(&[E], &mut round_matrix::ChildTrace)>,
    ) -> Result<(ChildObligations, leanvm_verifier::Read)> {
        let mut projections = round_matrix::Projections {
            advice,
            trace,
            ..Default::default()
        };
        let s = Shape::new(self, statement, header)?;
        // The same logical leaf can be encoded with different zero-prefix lengths.
        // The opening authenticates the whole reconstructed leaf. A recursive witness
        // likewise carries the whole leaf, which always has a full-width encoding.
        let (&lanes, bytes) = proof
            .split_last()
            .ok_or(crate::Error::Statement("empty execution proof"))?;
        let lanes = usize::from(lanes);
        require(
            (1..=1 << leanvm_verifier::INITIAL_FOLDING_FACTOR).contains(&lanes),
            "WHIR level-zero lane count",
        )?;
        let mut t = ProofTranscript::new(
            bytes,
            self.id,
            header.digest(statement),
            projections.trace.is_none(),
        );
        let root = Digest::from_halves(t.next_scalar()?, t.next_scalar()?);
        let ood = leanvm_verifier::read_ood(&mut t, s.stack, leanvm_verifier::OOD_GRINDING_BITS)?;
        let prefix = keccak::read(&mut t, &s, &mut projections)?;
        if let Some((_, trace)) = &mut projections.trace {
            trace.prefix_end = t.scalars_read();
        }
        let quadratic::Reduction {
            operands,
            y,
            z0,
            value,
            endpoints,
        } = quadratic::reduce(&mut t, &s, prefix, &mut projections)?;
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
        close(
            &mut t,
            &s,
            root,
            lanes,
            ood,
            &logical,
            p,
            endpoints,
            projections.trace.as_mut().map(|(_, t)| &mut **t),
        )?;
        let read = t.finish()?;
        require(
            advice.is_none_or(|v| v.len() == projections.claims.len()),
            "Keccak matrix advice length",
        )?;
        Ok((
            ChildObligations {
                tensor: claim,
                keccak: projections.claims,
            },
            read,
        ))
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
    lanes: usize,
    ood: leanvm_verifier::StackClaim<'static>,
    r: &LocalPoint,
    p: E,
    endpoints: Option<[keccak::Opening; 2]>,
    mut trace: Option<&mut round_matrix::ChildTrace>,
) -> Result<()> {
    let width = usize::from(s.header.word_bits);
    let extra = endpoints
        .into_iter()
        .flatten()
        .map(|(r, v)| (r, v, t.sample()))
        .collect::<Vec<_>>();
    if s.header.tiles.is_empty() {
        require(p == crate::transcript::ZERO, "empty initial tiling")?;
    }
    if !extra.is_empty() && !s.header.tiles.iter().any(|tile| tile.view == View::Bit) {
        require(
            extra.iter().all(|(_, v, _)| *v == crate::transcript::ZERO),
            "empty Keccak bit witness",
        )?;
    }
    let target = p + extra.iter().map(|(_, v, w)| *v * *w).sum::<E>();
    let open = sumcheck::verify(t, target, width + 6, 2)?;
    let v = t.next_scalar()?;
    let mut eval = |kind, view, p: &LocalPoint, source: &[E]| {
        let value = s.initial(view, p, source);
        if let Some(trace) = trace.as_deref_mut() {
            trace.tiling.push(round_matrix::TileEvaluation {
                kind,
                axes: [p.a.clone(), p.y.clone(), p.z.clone(), source.to_vec()],
                value,
            });
        }
        value
    };
    let (low, words) = open.point.split_at(6);
    let mut weight = tiling::word_basis(low) * eval(0, View::Word, r, words)
        + eval(1, View::Bit, r, &open.point);
    for (i, (q, _, mix)) in extra.iter().enumerate() {
        weight += *mix * eval(i + 2, View::Bit, q, &open.point);
    }
    require(open.value == weight * v, "initial tiling")?;
    let slices = t.next_scalars(64)?;
    require(dot(&eq_kernel(low), &slices) == v, "tiled bit slices")?;
    #[cfg(feature = "profile-verifier")]
    let _pcs = tracing::info_span!("Verify WHIR opening").entered();
    let (target, weight) = leanvm_verifier::ring_switch::ring_switch(words.to_vec(), &slices, t)?;
    let claims: [leanvm_verifier::StackClaim; 2] = [
        (
            Box::new(move |x| weight(&x[..width]) * eq_index(&x[width..], 0)),
            target,
        ),
        ood,
    ];
    #[cfg(feature = "prover")]
    if let Some(collector) = trace {
        collector.whir =
            whir_trace::read(t, root, s.stack, lanes, s.statement.log_inv_rate as usize)?;
        return Ok(());
    }
    leanvm_verifier::verify_stacked_opening(
        t,
        root,
        s.stack,
        lanes,
        s.statement.log_inv_rate as usize,
        &claims,
    )?;
    Ok(())
}
