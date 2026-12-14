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

/// Corrupt the verified child's RS64 message evaluation after the host
/// has finished its native checks. Re-prove the altered parent witness.
#[test]
fn outer_proof_binds_rs64_interpolated_claim() {
    use crate::description::WordSource::{Constant, Witness};
    use zoltraak_witness::{recursive_rs64, xmss_1_layer};

    let (app, source) = AggregateProgram::build_with_leaves(
        xmss::program().unwrap(),
        ENTRY,
        BooleanBackend::Rs64,
    )
    .unwrap();
    let app = app
        .with_signature_witness(|host, args| xmss_1_layer::witness_verify_signature(host, args))
        .with_recursive_witness(recursive_rs64::PROGRAM_ID, |id, host, args| {
            recursive_rs64::run(id, host, args)
        })
        .unwrap();
    let (pairs, sigs): (Vec<_>, Vec<_>) = fixture::batch_from(42, 3).into_iter().unzip();
    let child = app.prove_direct(&pairs[..2], &sigs[..2]).unwrap();
    let mut prepared = app
        .prepare_children(
            &pairs,
            &[Segment::Child(&child), Segment::Singleton(&sigs[2])],
        )
        .unwrap();
    // Parameter 2 holds 64 weights in eight chunks and the claim in chunk 8.
    let gate = common::END;
    let word = source.components[gate]
        .right
        .iter()
        .find_map(|tuple| match tuple.as_slice() {
            [Constant(common::PARAMETERS), _, Constant(2), Constant(8), Witness(i), _] => Some(*i),
            _ => None,
        })
        .expect("RS64 message claim in the recursive gate");
    prepared.execution_frames[gate][0][word as usize] ^= 1;
    let damaged = app.prove_prepared(&pairs, prepared).unwrap();
    assert!(app.verify(&pairs, &damaged).is_err());
}
