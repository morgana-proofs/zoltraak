//! Batch leanXMSS verification as ordinary calls, with private signature witnesses.
//! Public read-once cell i contains [public_key (32 bytes), message (32 bytes)].
//! The program has no RAM, instruction pointer, opcode table or signature input cells.

mod circuit;
pub(in crate::programs) const VERIFY_SIGNATURE: usize = circuit::VERIFY;
pub(in crate::programs) const KECCAK_PERMUTATION: usize = circuit::PERMUTATION;
#[cfg(feature = "prover")]
pub(in crate::programs) const SHORT_HASH: usize = circuit::SHORT;
pub mod dsl;
#[cfg(feature = "prover")]
mod witness;
#[cfg(feature = "prover")]
pub(in crate::programs) use witness::signature_frames;

use crate::Program;
use serde::{Deserialize, Serialize};

pub const COMPONENT_NAMES: [&str; 20] = [
    "verify_batch",
    "batch_next",
    "batch_done",
    "verify_signature",
    "chain_0",
    "chain_1",
    "chain_2",
    "chain_3",
    "wots_root",
    "wots_block",
    "wots_done",
    "path_next",
    "path_done",
    "leaf_first",
    "leaf_carry",
    "leaf_plain",
    "leaf_finish",
    "sponge_short",
    "sponge_full",
    "keccak_f",
];
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Claim {
    pub public_key: [u8; 32],
    pub message: [u8; 32],
}
impl Claim {
    pub fn words(&self) -> Vec<u64> {
        self.public_key
            .as_chunks::<8>()
            .0
            .iter()
            .chain(self.message.as_chunks::<8>().0.iter())
            .map(|b| u64::from_le_bytes(*b))
            .collect()
    }
}

pub fn program() -> Program {
    circuit::build()
}

fn prepare(program: &Program) -> crate::Result<crate::Verifier> {
    let profile = crate::verifier::Profile {
        boolean: crate::verifier::BooleanBackend::Rmfe16,
        ..Default::default()
    };
    crate::Verifier::new(crate::verifier::Program::from_rcs(program, profile)?)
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
