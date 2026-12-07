#![cfg(feature = "prover")]
#[allow(dead_code)]
#[path = "../examples/support/xmss_fixture.rs"]
mod fixture;
#[path = "../examples/programs/mod.rs"]
mod programs;
use rcs::programs::aggregate::{AggregateProgram, Segment};

#[test]
fn self_aggregation_with_mixed_and_recursive_ranges() {
    parallel::set_num_threads(1);
    exercise(programs::aggregate_reference::program().unwrap());
}

#[test]
fn dsl_self_aggregation_with_mixed_and_recursive_ranges() {
    parallel::set_num_threads(1);
    let program = programs::aggregate_dsl::program().unwrap();
    assert!(
        program.recursive_witness_source().unwrap() == include_str!("../witness/src/recursive.rs"),
        "regenerate the compiled recursive witness source"
    );
    exercise(program);
}

fn exercise(program: AggregateProgram) {
    let (pairs, signatures): (Vec<_>, Vec<_>) = fixture::batch_from(11, 5).into_iter().unzip();
    let first = program.prove_direct(&pairs[..2], &signatures[..2]).unwrap();
    let last = program.prove_direct(&pairs[3..], &signatures[3..]).unwrap();
    let empty = program.prove_direct(&[], &[]).unwrap();
    assert_eq!(
        program.verify(&[], &empty).unwrap(),
        program.verifier.empty_matrix_pair().unwrap()
    );
    let carried = program.verify(&pairs[..2], &first).unwrap();
    assert_eq!(carried, program.verifier.empty_matrix_pair().unwrap());
    let segments = [
        Segment::Child(&first),
        Segment::Singleton(&signatures[2]),
        Segment::Child(&last),
    ];
    let combined = program.prepare_children(&pairs, &segments).unwrap();
    assert_eq!(combined.ranges, [0..2, 2..3, 3..5]);
    assert!(combined.children.iter().all(|c| c.fresh.keccak.len() == 12));
    assert_eq!(
        program
            .verifier
            .fold_children(&combined.children, combined.fold.as_ref().unwrap())
            .unwrap(),
        combined.output
    );
    program.verifier.decide_pair(&combined.output).unwrap();
    assert!(program.prepare_children(&pairs, &segments[..2]).is_err());
    let mut wrong = pairs.clone();
    wrong.swap(0, 1);
    assert!(program.prepare_children(&wrong, &segments).is_err());
    drop(combined);
    let mixed = program
        .prove(
            &pairs[..3],
            &[Segment::Child(&first), Segment::Singleton(&signatures[2])],
        )
        .unwrap();
    let carried = program.verify(&pairs[..3], &mixed).unwrap();
    assert_ne!(carried, program.verifier.empty_matrix_pair().unwrap());
    assert!(program.verify(&pairs[1..4], &mixed).is_err());
    let root = program
        .prove(&pairs, &[Segment::Child(&mixed), Segment::Child(&last)])
        .unwrap();
    program.verify(&pairs, &root).unwrap();
    assert!(
        program
            .prepare_children(&pairs[..2], &[Segment::Child(&first)])
            .is_err()
    );
    let mut altered = first.clone();
    let merkle_byte = altered.proof.len() - 2;
    altered.proof[merkle_byte] ^= 1;
    assert!(
        program
            .prove(
                &pairs[..3],
                &[Segment::Child(&altered), Segment::Singleton(&signatures[2])]
            )
            .is_err()
    );
    let mut damaged = first;
    damaged.statement.public_input[5] ^= 1;
    assert!(program.verify(&pairs[..2], &damaged).is_err());
    assert!(
        program
            .prepare_children(
                &pairs[..3],
                &[Segment::Child(&damaged), Segment::Singleton(&signatures[2])]
            )
            .is_err()
    );
}
