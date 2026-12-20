//! Tiled recursive constraint systems with one packed-word WHIR commitment.
extern crate self as rcs;

#[path = "clean-dsl/mod.rs"]
pub mod clean_dsl;
pub mod description;
pub mod dsl;
pub mod error;
#[cfg(feature = "prover")]
mod kernels;
pub mod programs;
pub mod transcript;
pub mod verifier;

pub use description::{Component, Program, Statement};
pub use error::{Error, Result};
pub use leanvm_verifier::{Digest, E, K};

/// Number of base field words in the extension field encoding.
pub const EXTENSION_DEGREE: usize = 2;
pub const EXTENSION_BITS: usize = EXTENSION_DEGREE * 64;

/// Keep the concrete verifier field constructor at the representation boundary.
pub(crate) fn extension_from_bytes(bytes: &[u8]) -> E {
    let limbs = bytemuck::from_bytes::<[[u8; 8]; EXTENSION_DEGREE]>(bytes);
    let [lo, hi] = limbs.map(u64::from_le_bytes);
    E::new(lo, hi)
}

/// LeanVM transcript bytes. Execution proofs append their level-zero row width in words.
pub type Proof = Vec<u8>;
pub use verifier::Verifier;

/// Version of the source RCS program description.
pub const PROTOCOL_VERSION: u32 = 14;
