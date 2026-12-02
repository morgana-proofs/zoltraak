//! Oracle reductions in verification order. No witness data is read here.

pub mod coefficients;
pub mod gkr;
pub mod jagged;
pub mod linear;
mod matrices;
pub mod multiclaim;
pub mod pcs;
pub mod product;
pub(crate) mod profile;
pub mod ring_switch;
pub mod sumcheck;

use crate::description::{Layout, ProgramLayout};
use crate::transcript::ProofTranscript;
use crate::{Digest, Program, Proof, Result, Statement};

/// A fixed verifier, constructed once and reused across statements and proofs.
///
/// The immutable borrow keeps validated matrices and cached dimensions together.
/// `program_domain` is trusted, precomputed configuration, never proof data.
pub struct Verifier<'a> {
    program: &'a Program,
    program_domain: Digest,
    layout: ProgramLayout,
    boundary_maps: coefficients::PreparedBoundaryMaps,
    #[cfg(feature = "flock")]
    flock: crate::flock::PreparedChecks,
}

impl<'a> Verifier<'a> {
    pub fn new(program: &'a Program, program_domain: Digest) -> Result<Self> {
        Ok(Self {
            program,
            program_domain,
            #[cfg(feature = "flock")]
            flock: crate::flock::PreparedChecks::new(program),
            layout: ProgramLayout::new(program)?,
            boundary_maps: coefficients::PreparedBoundaryMaps::new(program),
        })
    }

    /// Validate statement metadata and derive its count-dependent layout.
    pub fn layout(&self, statement: &Statement) -> Result<Layout> {
        self.layout.layout(statement)
    }

    pub fn verify(&self, statement: &Statement, proof: &Proof) -> Result<()> {
        let _span = profile::span!("Verify RCS");
        let program = self.program;
        let layout = {
            let _span = profile::span!("Verify layout");
            self.layout(statement)?
        };
        let statement_digest = {
            let _span = profile::span!("Verify statement digest");
            statement.digest()?
        };
        let mut transcript = ProofTranscript::new(
            proof,
            crate::description::proof_domain(self.program_domain),
            statement_digest,
            true,
        );
        let commitment = pcs::read_commitment(&mut transcript, layout.stack_log)?;
        let boundary = {
            let _span = profile::span!("Verify RAM boundary");
            product::read_boundary(&mut transcript, statement)?
        };
        let permutation = product::verify(&mut transcript, program, statement, &layout, &boundary)?;
        let lambda = transcript.sample();
        let selection =
            self.boundary_maps
                .selection(&statement.counts, &layout, &permutation, lambda);
        #[allow(unused_mut)]
        let mut claims = vec![selection];
        #[cfg(not(feature = "flock"))]
        claims.extend(gkr::reduce(
            &mut transcript,
            program,
            statement,
            &layout,
            &self.boundary_maps,
        )?);
        #[cfg(not(feature = "flock"))]
        let dense = {
            let bits = multiclaim::reduce(&mut transcript, &claims, &layout)?;
            let packed = ring_switch::verify(&mut transcript, &layout, &bits)?;
            jagged::verify(&mut transcript, program, statement, &layout, &packed)?
        };
        #[cfg(feature = "flock")]
        let dense = {
            let mut flock_claims =
                crate::flock::verify(&mut transcript, program, statement, &self.flock)?;
            let ports = crate::flock::reduction::PortLayout::new(program, &layout);
            let bits = multiclaim::reduce_ports(&mut transcript, &claims, &ports)?;
            flock_claims.insert(
                0,
                crate::flock::reduction::rcs_claim(program, statement, &ports, bits),
            );
            crate::flock::reduction::verify(
                &mut transcript,
                program,
                statement,
                &layout,
                flock_claims,
            )?
        };
        pcs::verify(&mut transcript, statement, &layout, commitment, dense)?;
        transcript.finish()?;
        Ok(())
    }
}
