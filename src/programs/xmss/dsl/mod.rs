//! Opt-in word DSL implementation of the standalone XMSS program.
//! The component IDs and the native Keccak relation are shared with the reference.
mod circuit;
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
        include_str!("../../../../witness/src/xmss.rs")
    );
    let (c, s): (Vec<_>, Vec<_>) = fixture::batch_from(51, 3).into_iter().unzip();
    assert_eq!(
        model.solve_frames(&c, &s).unwrap(),
        model.solve_frames_interpreted(&c, &s).unwrap()
    );

    use super::circuit::VERIFY;
    let graph = model.program.kernel(VERIFY as u32).unwrap().witness_graph();
    let mut scheduler = crate::dsl2::scheduler::Scheduler::default();
    let mut address = scheduler.hint();
    for group in graph.groups.iter().filter(|group| group.completes_frame()) {
        assert_eq!(group.preimage, [graph.inputs[0].id]);
        scheduler.schedule(&[address.dependency()], vec![group]).unwrap();
    }
    assert_eq!(scheduler.pending_groups(), 1);
    scheduler.publish(&mut address, 0usize).unwrap();
    assert!(scheduler.pop_ready().unwrap().completes_frame());
    let frames = signature_frames(*address.value().unwrap(), &c[0], &s[0]).unwrap();
    assert!(scheduler.pop_ready().is_none());
    let (_, interpreted) = model.solve_frames_interpreted(&c[..1], &s[..1]).unwrap();
    for (compiled, interpreted) in frames.iter().zip(&interpreted) {
        if !compiled.is_empty() {
            assert_eq!(compiled, interpreted);
        }
    }
}
