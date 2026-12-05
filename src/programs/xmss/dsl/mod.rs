//! Opt-in word DSL implementation of the standalone XMSS program.
//! The component IDs and the native Keccak relation are shared with the reference.
mod circuit;
#[cfg(feature = "prover")]
use crate::{Error, Result, dsl::NativeHost};
#[cfg(feature = "prover")]
#[rustfmt::skip]
mod generated;
#[cfg(feature = "prover")]
mod witness;
#[cfg(feature = "prover")]
pub(in crate::programs) use witness::signature_frames;

pub(in crate::programs) fn source() -> crate::Result<crate::Program> {
    Ok(circuit::build()?.source)
}

pub struct XmssProgram {
    pub program: crate::dsl::Program,
    pub verifier: crate::Verifier,
}

impl XmssProgram {
    pub fn new() -> crate::Result<Self> {
        let program = circuit::build()?;
        let verifier = super::prepare(&program.source)?;
        Ok(Self { program, verifier })
    }
    /// Regenerate the bounded signature subtree used by the native witness coordinator.
    pub fn signature_witness_source(&self) -> crate::Result<String> {
        use super::circuit::{PERMUTATION, VERIFY};
        self.program
            .rust_witness(VERIFY as u32, &super::COMPONENT_NAMES[VERIFY..PERMUTATION])
    }
}

#[cfg(all(test, feature = "prover"))]
#[path = "../../../../examples/support/xmss_fixture.rs"]
mod fixture;

#[cfg(all(test, feature = "prover"))]
#[test]
fn generated_signature_witness_matches_its_definition() {
    let model = XmssProgram::new().unwrap();
    assert_eq!(
        model.signature_witness_source().unwrap(),
        include_str!("generated.rs")
    );
    let (c, s): (Vec<_>, Vec<_>) = fixture::batch_from(51, 3).into_iter().unzip();
    assert_eq!(
        model.solve_frames(&c, &s).unwrap(),
        model.solve_frames_interpreted(&c, &s).unwrap()
    );
}
