use rcs::program_registry;
use rcs::programs::xmss_1_layer::{COMPONENTS, ENTRY};
use rcs::programs::xmss_legacy::dsl::XmssProgram;

program_registry!(COMPONENTS);

pub fn definition() -> rcs::Result<XmssProgram> {
    XmssProgram::from_target(PROGRAM_REGISTRY.target(ENTRY))
}

#[cfg(feature = "prover")]
pub fn program() -> rcs::Result<XmssProgram> {
    Ok(definition()?.with_witness(
        |host, args| zoltraak_witness::xmss_legacy::witness_verify_signature(host, args),
        |id, host, args| zoltraak_witness::xmss_batch::run(id, host, args),
    ))
}
