use super::*;
#[allow(dead_code)]
#[path = "../../../examples/support/xmss_fixture.rs"]
pub(super) mod fixture;

/// Corrupt the recursive Merkle witness *after* native child verification and
/// witness generation. The outer commitment and proof are regenerated.
#[test]
fn outer_proof_checks_the_child_opening() {
    check_corrupted_opening(AggregateProgram::new().unwrap());
}

#[test]
fn dsl_outer_proof_checks_the_child_opening() {
    check_corrupted_opening(AggregateProgram::new_dsl().unwrap());
}

fn check_corrupted_opening(app: AggregateProgram) {
    let app = app
        .with_signature_witness(
            |host, args| zoltraak_witness::xmss_1_layer::witness_verify_signature(host, args),
        )
        .with_recursive_witness(zoltraak_witness::recursive::PROGRAM_ID, |id, host, args| {
            zoltraak_witness::recursive::run(id, host, args)
        })
        .unwrap();
    let (pairs, sigs): (Vec<_>, Vec<_>) = fixture::batch_from(16, 3).into_iter().unzip();
    let child = app.prove_direct(&pairs[..2], &sigs[..2]).unwrap();
    let mut prepared = app
        .prepare_children(
            &pairs,
            &[Segment::Child(&child), Segment::Singleton(&sigs[2])],
        )
        .unwrap();
    let mut trace = crate::verifier::round_matrix::ChildTrace::default();
    app.verifier
        .trace_child(&child.statement, &child.header, &child.proof, &mut trace)
        .unwrap();
    let mut ancestors = std::collections::BTreeSet::new();
    let mut duplicate_queries = 0;
    for (level, t) in trace.whir.iter().enumerate() {
        let mut unique = std::collections::BTreeSet::new();
        for &i in &t.queries {
            unique.insert(i);
            let mut pos = (1u64 << t.depth) | i;
            while pos > 1 {
                pos >>= 1;
                ancestors.insert((level, pos));
            }
        }
        duplicate_queries += t.queries.len() - unique.len();
    }
    let steps = &prepared.execution_frames[merkle::LEFT..merkle::END - 1];
    assert_eq!(steps.iter().map(Vec::len).sum::<usize>(), ancestors.len());
    assert_eq!(
        prepared.execution_frames[merkle::END - 1].len(),
        duplicate_queries
    );
    prepared.execution_frames[merkle::LEFT][0][8] ^= 1;
    let bad = app.prove_prepared(&pairs, prepared).unwrap();
    assert!(app.verify(&pairs, &bad).is_err());
}
