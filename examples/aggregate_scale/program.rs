use rcs::program_registry;
use rcs::programs::aggregate::{self, AggregateProgram};
use rcs::programs::xmss_1_layer::{COMPONENTS, ENTRY as LEAF_ENTRY};

program_registry!(COMPONENTS);

pub fn definition() -> rcs::Result<AggregateProgram> {
    AggregateProgram::with_leaf_target(PROGRAM_REGISTRY.target(LEAF_ENTRY), aggregate::ENTRY)
}

#[cfg(feature = "prover")]
pub fn program() -> rcs::Result<AggregateProgram> {
    use zoltraak_witness::{recursive, xmss_1_layer};

    definition()?
        .with_signature_witness(|host, args| xmss_1_layer::witness_verify_signature(host, args))
        .with_recursive_witness(recursive::PROGRAM_ID, |id, host, args| {
            recursive::run(id, host, args)
        })
}

#[cfg(feature = "prover")]
pub fn program_rs64() -> rcs::Result<AggregateProgram> {
    use zoltraak_witness::{recursive_rs64, xmss_1_layer};

    AggregateProgram::new_rs64()?
        .with_signature_witness(|host, args| xmss_1_layer::witness_verify_signature(host, args))
        .with_recursive_witness(recursive_rs64::PROGRAM_ID, |id, host, args| {
            recursive_rs64::run(id, host, args)
        })
}
