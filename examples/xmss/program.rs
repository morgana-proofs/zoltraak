use rcs::program_registry;
use rcs::programs::xmss_1_layer::{self, COMPONENTS, ENTRY, XmssProgram};

program_registry!(COMPONENTS);

pub fn definition() -> rcs::Result<XmssProgram> {
    XmssProgram::from_target(PROGRAM_REGISTRY.target(ENTRY))
}

pub fn verifier() -> rcs::Result<rcs::Verifier> {
    xmss_1_layer::verifier_with_target(PROGRAM_REGISTRY.target(ENTRY))
}

#[cfg(feature = "prover")]
pub fn program() -> rcs::Result<XmssProgram> {
    Ok(definition()?.with_witness(
        |host, args| zoltraak_witness::xmss_1_layer::witness_verify_signature(host, args),
        |id, host, args| zoltraak_witness::xmss_batch::run(id, host, args),
    ))
}
