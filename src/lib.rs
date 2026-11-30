//! Recursive constraint systems with a single packed witness commitment.
//!
//! Coordinates are little endian: bits/words, instances, then components.
//! The verifier consists of oracle reductions; only the final PCS opening
//! authenticates the resulting claim against the initial commitment.

pub mod boolean;
pub mod claims;
#[cfg(feature = "flock")]
mod flock;
pub mod compiler;
pub mod description;
pub mod error;
pub mod gkr_layout;
pub mod programs;
mod shared_keccak;
pub mod transcript;
pub mod verifier;
pub mod witness_claim;

pub use description::{Component, Program, Statement};
pub use error::{Error, Result};
pub use leanvm_verifier::{Digest, E, K, Proof};
pub use verifier::Verifier;

/// Versioned RCS description and Fiat-Shamir domain.
pub const PROTOCOL_VERSION: u32 = 10;

#[cfg(feature = "prover")]
mod kernels;
#[cfg(feature = "prover")]
pub mod prover;
