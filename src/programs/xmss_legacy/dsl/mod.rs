//! Compiled word DSL for the legacy two-layer scheme.
pub type XmssProgram = super::super::xmss_dsl::XmssProgram<super::super::xmss_dsl::Legacy>;

#[cfg(all(test, feature = "prover"))]
#[path = "../../../../examples/support/xmss_legacy_fixture.rs"]
mod fixture;

#[cfg(all(test, feature = "prover"))]
#[test]
fn generated_signature_witness_matches_its_definition() {
    let model = XmssProgram::new().unwrap().with_witness(
        |host, args| zoltraak_witness::xmss_legacy::witness_verify_signature(host, args),
        |id, host, args| zoltraak_witness::xmss_batch::run(id, host, args),
    );
    assert_eq!(
        model.signature_witness_source().unwrap(),
        include_str!("../../../../witness/src/xmss_legacy.rs")
    );
    let (c, s): (Vec<_>, Vec<_>) = fixture::batch_from(51, 3).into_iter().unzip();
    assert_eq!(
        model.solve_frames(&c, &s).unwrap(),
        model.solve_frames_interpreted(&c, &s).unwrap()
    );

    use crate::{literal_id, programs::xmss_dsl::circuit::{self as components, REGISTRY}};
    let graph = model.program.kernel(literal_id!(REGISTRY; components::verify) as u32).unwrap().witness_graph();
    let mut scheduler = crate::dsl::scheduler::Scheduler::default();
    let address = scheduler.hint();
    for group in graph.groups.iter().filter(|group| group.completes_frame()) {
        assert_eq!(group.preimage, [graph.inputs[0].id]);
        scheduler.schedule(&[address.dependency()], vec![group]).unwrap();
    }
    assert_eq!(scheduler.pending_groups(), 1);
    scheduler.publish(&address, 0usize).unwrap();
    assert!(scheduler.pop_ready().unwrap().completes_frame());
    let frames = XmssProgram::signature_frames(
        |host, args| zoltraak_witness::xmss_legacy::witness_verify_signature(host, args),
        *address.value().unwrap(),
        &c[0],
        &s[0],
    ).unwrap();
    assert!(scheduler.pop_ready().is_none());
    let (_, interpreted) = model.solve_frames_interpreted(&c[..1], &s[..1]).unwrap();
    for (compiled, interpreted) in frames.iter().zip(&interpreted) {
        if !compiled.is_empty() {
            assert_eq!(compiled, interpreted);
        }
    }
}
