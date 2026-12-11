//! One height-32 leanXMSS tree with 64 WOTS+C digits and 100 Keccak-f calls.
use super::xmss_dsl::{self, Single};
pub use super::xmss_dsl::Claim;
pub use super::xmss_dsl::circuit::{ENTRY, REGISTRY as COMPONENTS};
pub type XmssProgram = xmss_dsl::XmssProgram<Single>;

#[cfg(feature = "prover")]
pub type SignatureKernel = xmss_dsl::witness::SignatureKernel<Single>;

pub fn program() -> crate::Result<crate::Program> {
    xmss_dsl::source::<Single>()
}
pub(super) fn program_with_target(
    target: crate::dsl::typed::Target<'static, bool>,
) -> crate::Result<crate::Program> {
    xmss_dsl::source_with_target::<Single>(target)
}
pub fn verifier() -> crate::Result<crate::Verifier> {
    xmss_dsl::prepare(&program()?)
}

pub fn verifier_with_target(
    target: crate::dsl::typed::Target<'static, bool>,
) -> crate::Result<crate::Verifier> {
    xmss_dsl::prepare(&program_with_target(target)?)
}
