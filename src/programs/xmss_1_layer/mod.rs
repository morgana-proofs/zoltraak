//! One height-32 leanXMSS tree with 64 WOTS+C digits and 100 Keccak-f calls.
use super::xmss_dsl::{self, Single};
pub use super::xmss_dsl::{COMPONENT_NAMES, Claim};
pub type XmssProgram = xmss_dsl::XmssProgram<Single>;
#[cfg(feature = "prover")]
pub(in crate::programs) use xmss_dsl::layout::SHORT as SHORT_HASH;
pub(in crate::programs) use xmss_dsl::layout::{
    PERMUTATION as KECCAK_PERMUTATION, VERIFY as VERIFY_SIGNATURE,
};

pub fn program() -> crate::Result<crate::Program> {
    xmss_dsl::source::<Single>()
}
pub fn verifier() -> crate::Result<crate::Verifier> {
    xmss_dsl::prepare(&program()?)
}
