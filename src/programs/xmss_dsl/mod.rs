//! Shared word-DSL lowering of the two XMSS signature formats.
mod circuit;
pub(in crate::programs) mod layout;
#[cfg(feature = "prover")]
mod witness;
use crate::Program;
use serde::{Deserialize, Serialize};

pub const COMPONENT_NAMES: [&str; 20] = [
    "verify_batch",
    "batch_next",
    "batch_done",
    "verify_signature",
    "chain_0",
    "chain_1",
    "chain_2",
    "chain_3",
    "wots_root",
    "wots_block",
    "wots_done",
    "path_next",
    "path_done",
    "leaf_first",
    "leaf_carry",
    "leaf_plain",
    "leaf_finish",
    "sponge_short",
    "sponge_full",
    "keccak_f",
];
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

pub struct XmssProgram<S> {
    pub program: crate::dsl::Program,
    pub verifier: crate::Verifier,
    scheme: std::marker::PhantomData<S>,
}
pub(super) fn source<S: Scheme>() -> crate::Result<Program> {
    Ok(circuit::build(S::SINGLE_LAYER)?.source)
}
impl<S: Scheme> XmssProgram<S> {
    pub fn new() -> crate::Result<Self> {
        let program = circuit::build(S::SINGLE_LAYER)?;
        let verifier = prepare(&program.source)?;
        Ok(Self {
            program,
            verifier,
            scheme: std::marker::PhantomData,
        })
    }
    pub fn batch_witness_source(&self) -> crate::Result<String> {
        let kernels = (layout::ROOT..=layout::BATCH_DONE)
            .map(|id| self.program.kernel(id as u32))
            .collect::<crate::Result<Vec<_>>>()?;
        crate::dsl::rust_recursive_witness(&kernels)
    }
    pub fn signature_witness_source(&self) -> crate::Result<String> {
        self.program.rust_witness(
            layout::VERIFY as u32,
            &COMPONENT_NAMES[layout::VERIFY..layout::PERMUTATION],
        )
    }
}
