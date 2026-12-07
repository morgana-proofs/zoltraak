//! Tiled recursive constraint systems with one packed-word WHIR commitment.
#[cfg(all(test, feature = "prover"))]
extern crate self as rcs;

pub mod compiler;
pub mod description;
pub mod dsl;
pub mod error;
#[cfg(feature = "flock")]
pub mod flock;
#[cfg(feature = "prover")]
mod kernels;
pub mod programs;
pub mod transcript;
pub mod verifier;

pub use description::{Component, Program, Statement};
pub use error::{Error, Result};
pub use leanvm_verifier::{Digest, E, K, Proof};
pub use verifier::Verifier;

/// Version of the source RCS program description.
pub const PROTOCOL_VERSION: u32 = 14;
