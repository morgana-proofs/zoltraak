//! Tiled recursive constraint systems with one packed-word WHIR commitment.
extern crate self as rcs;

pub mod description;
pub mod dsl;
pub mod error;
#[cfg(feature = "prover")]
mod kernels;
pub mod programs;
pub mod transcript;
pub mod verifier;

pub use description::{Component, Program, Statement};
pub use error::{Error, ErrorPath, ErrorType, Result};
pub use leanvm_verifier::{Digest, E, K};
/// LeanVM transcript bytes. Execution proofs append their level-zero row width in words.
pub type Proof = Vec<u8>;
pub use verifier::{Predicate, Verifier};

/// Version of the source RCS program description.
pub const PROTOCOL_VERSION: u32 = 14;
