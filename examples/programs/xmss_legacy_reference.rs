use rcs::programs::xmss_legacy;

pub fn verifier() -> rcs::Result<rcs::Verifier> {
    xmss_legacy::verifier()
}

#[cfg(feature = "prover")]
pub fn program() -> rcs::Result<xmss_legacy::XmssProgram> {
    xmss_legacy::XmssProgram::new()
}
