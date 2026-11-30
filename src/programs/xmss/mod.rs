//! Batch leanXMSS verification as ordinary calls, with private signature witnesses.
//! Public read-once cell i contains [public_key (32 bytes), message (32 bytes)].
//! The program has no RAM, instruction pointer, opcode table or signature input cells.

mod circuit;
#[cfg(feature = "prover")]
mod witness;

use crate::Program;
use serde::{Deserialize, Serialize};

/// Fixed Fiat-Shamir domain for this XMSS program, generated offline.
pub const PROGRAM_DOMAIN: crate::Digest = crate::Digest([
    166, 46, 144, 2, 245, 175, 139, 16, 194, 184, 58, 166, 84, 167, 248, 51, 174, 143, 33, 54, 199,
    133, 219, 155, 209, 21, 213, 41, 224, 119, 101, 166,
]);

pub const COMPONENT_NAMES: [&str; 19] = [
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
    "keccak_short",
    "keccak_full",
];
pub const KECCAK_COMPONENTS: std::ops::Range<usize> = 17..19;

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
    circuit::build().0
}

#[cfg(feature = "prover")]
pub struct XmssProgram {
    pub program: Program,
    compiled: crate::prover::CompiledProgram,
    functions: Vec<circuit::Function>,
}

#[cfg(feature = "prover")]
impl Default for XmssProgram {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(feature = "prover")]
impl XmssProgram {
    pub fn new() -> Self {
        let (program, functions) = circuit::build();
        let compiled = crate::prover::CompiledProgram::new(&program, PROGRAM_DOMAIN);
        Self {
            program,
            compiled,
            functions,
        }
    }

    /// Precomputed domain of the fixed program.
    pub fn domain(&self) -> crate::Digest {
        self.compiled.domain()
    }
}
