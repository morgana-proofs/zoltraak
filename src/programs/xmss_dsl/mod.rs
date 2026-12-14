//! Word DSL for single-layer XMSS.
use crate::{literal_id, programs::xmss_dsl::circuit::{self as components, REGISTRY}};
pub(in crate::programs) mod circuit;
pub(in crate::programs) mod layout;
#[cfg(feature = "prover")]
pub(super) mod witness;
#[cfg(feature = "prover")]
pub(super) mod sharing;
use crate::Program;
use crate::dsl::typed::{ComponentRegistry, Target};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Claim {
    pub public_key: [u8; 32],
    pub message: [u8; 32],
}
impl Claim {
    pub fn words(&self) -> Vec<u64> {
        self.public_key
            .as_chunks::<8>()
            .0
            .iter()
            .chain(self.message.as_chunks::<8>().0.iter())
            .map(|b| u64::from_le_bytes(*b))
            .collect()
    }
}

pub(super) fn prepare(program: &Program) -> crate::Result<crate::Verifier> {
    let profile = crate::verifier::Profile {
        boolean: crate::verifier::BooleanBackend::Rmfe16,
        ..Default::default()
    };
    crate::Verifier::new(crate::verifier::Program::from_rcs(program, profile)?)
}

pub struct XmssProgram {
    pub program: crate::dsl::Program,
    pub verifier: crate::Verifier,
    registry: ComponentRegistry<'static, bool>,
    #[cfg(feature = "prover")]
    witness: Option<witness::Compiled>,
}
pub(super) fn source() -> crate::Result<Program> {
    Ok(circuit::build()?.source)
}
pub(super) fn source_with_target(
    target: Target<'static, bool>,
) -> crate::Result<Program> {
    Ok(circuit::build_target(target)?.source)
}
impl XmssProgram {
    /// Build the program definition and verifier key. Executables attach witness kernels separately.
    pub fn new() -> crate::Result<Self> {
        Self::from_target(REGISTRY.target(circuit::ENTRY))
    }

    /// Select the registry for the fixed XMSS witness layout.
    pub fn from_target(target: Target<'static, bool>) -> crate::Result<Self> {
        let registry = target.registry();
        let program = circuit::build_target(target)?;
        let verifier = prepare(&program.source)?;
        Ok(Self {
            program,
            verifier,
            registry,
            #[cfg(feature = "prover")]
            witness: None,
        })
    }
    pub fn batch_witness_source(&self) -> crate::Result<String> {
        let kernels = (literal_id!(REGISTRY; components::entry)..=literal_id!(REGISTRY; components::batch_done))
            .map(|id| self.program.kernel(id as u32))
            .collect::<crate::Result<Vec<_>>>()?;
        let mut source = crate::dsl::rust_recursive_witness(&kernels)?;
        let names = self.registry.names::<{ REGISTRY.len() }>();
        use std::fmt::Write;
        writeln!(source, "\n/// XMSS component symbols indexed by their resolved IDs.").unwrap();
        writeln!(
            source,
            "pub const COMPONENT_NAMES: [&str; {}] = {:?};",
            names.len(),
            names,
        ).unwrap();
        let symbols = self.registry.symbols::<{ REGISTRY.len() }>();
        writeln!(source, "\n/// Symbolic component identities and their linked numeric IDs.").unwrap();
        writeln!(source, "pub const COMPONENT_IDS: [(&str, usize); {}] = [", symbols.len()).unwrap();
        for (id, symbol) in symbols.into_iter().enumerate() {
            writeln!(source, "    ({symbol:?}, {id}),").unwrap();
        }
        writeln!(source, "];").unwrap();
        Ok(source)
    }
    pub fn signature_witness_source(&self) -> crate::Result<String> {
        let names = self.registry.names::<{ REGISTRY.len() }>();
        self.program.rust_witness(
            literal_id!(REGISTRY; components::verify) as u32,
            &names[literal_id!(REGISTRY; components::verify)..literal_id!(REGISTRY; components::keccak_f)],
        )
    }
}
