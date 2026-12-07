//! Batch leanXMSS verification as ordinary calls, with private signature witnesses.
//! Public read-once cell i contains [public_key (32 bytes), message (32 bytes)].
//! The program has no RAM, instruction pointer, opcode table or signature input cells.

mod circuit;
pub mod dsl;
#[cfg(feature = "prover")]
mod witness;

use crate::Program;

use super::xmss_dsl::prepare;
pub use super::xmss_dsl::{COMPONENT_NAMES, Claim};
pub fn program() -> Program {
    circuit::build()
}

/// Prepare the fixed XMSS verifier without linking the prover.
pub fn verifier() -> crate::Result<crate::Verifier> {
    prepare(&program())
}

#[cfg(feature = "prover")]
pub struct XmssProgram {
    pub verifier: crate::Verifier,
    pub program: Program,
}

#[cfg(feature = "prover")]
impl XmssProgram {
    pub fn new() -> crate::Result<Self> {
        let program = program();
        Ok(Self {
            verifier: prepare(&program)?,
            program,
        })
    }
}
