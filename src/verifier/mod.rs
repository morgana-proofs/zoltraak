//! Oracle reductions in verification order. No witness data is read here.

pub mod gkr;
pub mod jagged;
pub mod linear;
pub mod pcs;
pub mod product;
pub mod ring_switch;
pub mod sumcheck;

use crate::transcript::ProofTranscript;
use crate::{Program, Proof, Result, Statement};

pub fn verify(program: &Program, statement: &Statement, proof: &Proof) -> Result<()> {
    let layout = program.layout(statement)?;
    let mut transcript = ProofTranscript::new(proof, program.digest()?, statement.digest()?, true);
    let commitment = pcs::read_commitment(&mut transcript, layout.stack_log)?;
    let boundary = product::read_boundary(&mut transcript, statement)?;
    let permutation = product::verify(&mut transcript, program, statement, &layout, &boundary)?;
    let selection =
        linear::verify_selection(&mut transcript, program, statement, &layout, &permutation)?;
    let bits = gkr::verify(&mut transcript, program, statement, &layout)?;
    let mut claims = vec![selection];
    for bits in &bits {
        claims.push(ring_switch::verify(&mut transcript, &layout, bits)?);
    }
    let dense = jagged::verify(&mut transcript, program, statement, &layout, &claims)?;
    pcs::verify(&mut transcript, statement, &layout, commitment, dense)?;
    transcript.finish()?;
    Ok(())
}
