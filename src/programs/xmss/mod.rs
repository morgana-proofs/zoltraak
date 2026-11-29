//! Batch leanXMSS verification as ordinary calls, with private signature witnesses.
//! Public read-once cell i contains [public_key (32 bytes), message (32 bytes)].
//! The program has no RAM, instruction pointer, opcode table or signature input cells.

mod circuit;
#[cfg(feature = "prover")]
mod witness;

use crate::Program;
use serde::{Deserialize, Serialize};

pub const COMPONENT_NAMES: [&str; 19] = [
    "verify_batch",
    "batch_next",
    "batch_done",
    "verify_signature",
    "chain_0",
    "chain_1",
    "chain_2",
    "chain_3",
    "wots_bottom",
    "wots_top",
    "path_next",
    "path_done",
    "hash_wots_leaf",
    "hash_chain",
    "hash_node",
    "hash_message_bottom",
    "hash_message_top",
    "keccak_absorb",
    "keccak_finish",
];
pub const KECCAK_COMPONENTS: std::ops::Range<usize> = 13..19;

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
        let compiled = crate::prover::CompiledProgram::new(&program);
        Self {
            program,
            compiled,
            functions,
        }
    }
}
