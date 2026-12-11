//! Shared word-DSL lowering of the two XMSS signature formats.
use crate::{literal_id, programs::xmss_dsl::circuit::{self as components, REGISTRY}};
pub(in crate::programs) mod circuit;
pub(in crate::programs) mod layout;
#[cfg(feature = "prover")]
pub(super) mod witness;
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

#[doc(hidden)]
pub trait Scheme: Sync {
    const SINGLE_LAYER: bool;
    #[cfg(feature = "prover")]
    type Signature: Sync;
    #[cfg(feature = "prover")]
    fn index(sig: &Self::Signature) -> u32;
    #[cfg(feature = "prover")]
    fn randomizer(sig: &Self::Signature, ctx: u64) -> &[u8; 16];
    #[cfg(feature = "prover")]
    fn path(sig: &Self::Signature, ctx: u64) -> &[[u8; 16]];
    #[cfg(feature = "prover")]
    fn values(sig: &Self::Signature, ctx: u64) -> &[[u8; 16]];
}
pub struct Single;
pub struct Legacy;
impl Scheme for Single {
    const SINGLE_LAYER: bool = true;
    #[cfg(feature = "prover")]
    type Signature = lean_xmss::LeanXmssSignature;
    #[cfg(feature = "prover")]
    fn index(sig: &Self::Signature) -> u32 {
        sig.leaf_index()
    }
    #[cfg(feature = "prover")]
    fn randomizer(sig: &Self::Signature, _: u64) -> &[u8; 16] {
        lean_xmss::internals::sig_randomizer(sig)
    }
    #[cfg(feature = "prover")]
    fn path(sig: &Self::Signature, _: u64) -> &[[u8; 16]] {
        lean_xmss::internals::sig_path(sig)
    }
    #[cfg(feature = "prover")]
    fn values(sig: &Self::Signature, _: u64) -> &[[u8; 16]] {
        lean_xmss::internals::sig_chain_values(sig)
    }
}
#[cfg(feature = "prover")]
fn legacy_layer(
    sig: &lean_xmss_legacy::LeanXmssSignature,
    ctx: u64,
) -> &lean_xmss_legacy::internals::LayerSignature {
    use lean_xmss_legacy::internals::{sig_bottom, sig_top};
    if ctx >> 32 & 1 == 0 {
        sig_bottom(sig)
    } else {
        sig_top(sig)
    }
}
impl Scheme for Legacy {
    const SINGLE_LAYER: bool = false;
    #[cfg(feature = "prover")]
    type Signature = lean_xmss_legacy::LeanXmssSignature;
    #[cfg(feature = "prover")]
    fn index(sig: &Self::Signature) -> u32 {
        sig.leaf_index()
    }
    #[cfg(feature = "prover")]
    fn randomizer(sig: &Self::Signature, ctx: u64) -> &[u8; 16] {
        legacy_layer(sig, ctx).randomizer()
    }
    #[cfg(feature = "prover")]
    fn path(sig: &Self::Signature, ctx: u64) -> &[[u8; 16]] {
        legacy_layer(sig, ctx).path()
    }
    #[cfg(feature = "prover")]
    fn values(sig: &Self::Signature, ctx: u64) -> &[[u8; 16]] {
        legacy_layer(sig, ctx).chain_values()
    }
}

pub struct XmssProgram<S: Scheme> {
    pub program: crate::dsl::Program,
    pub verifier: crate::Verifier,
    registry: ComponentRegistry<'static, bool>,
    #[cfg(feature = "prover")]
    witness: Option<witness::Compiled<S>>,
    scheme: std::marker::PhantomData<S>,
}
pub(super) fn source<S: Scheme>() -> crate::Result<Program> {
    Ok(circuit::build(S::SINGLE_LAYER)?.source)
}
pub(super) fn source_with_target<S: Scheme>(
    target: Target<'static, bool>,
) -> crate::Result<Program> {
    Ok(circuit::build_target(S::SINGLE_LAYER, target)?.source)
}
impl<S: Scheme> XmssProgram<S> {
    /// Build the program definition and verifier key. Executables attach witness kernels separately.
    pub fn new() -> crate::Result<Self> {
        Self::from_target(REGISTRY.target(circuit::ENTRY))
    }

    /// Select the registry for the fixed XMSS witness layout.
    pub fn from_target(target: Target<'static, bool>) -> crate::Result<Self> {
        let registry = target.registry();
        let program = circuit::build_target(S::SINGLE_LAYER, target)?;
        let verifier = prepare(&program.source)?;
        Ok(Self {
            program,
            verifier,
            registry,
            #[cfg(feature = "prover")]
            witness: None,
            scheme: std::marker::PhantomData,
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
