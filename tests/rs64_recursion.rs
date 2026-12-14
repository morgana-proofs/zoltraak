#![cfg(feature = "prover")]
#[allow(dead_code)]
#[path = "../examples/support/xmss_fixture.rs"]
mod fixture;
#[path = "../examples/programs/mod.rs"]
mod programs;

use rcs::programs::aggregate::Segment;
use rcs::verifier::BooleanBackend;

#[test]
fn rs64_verifies_direct_and_recursive_children_under_one_key() {
    parallel::set_num_threads(2);
    let app = programs::aggregate_dsl::program_rs64().unwrap();
    assert!(
        app.recursive_witness_source().unwrap()
            == include_str!("../.local/witness/src/recursive_rs64.rs"),
        "regenerate the compiled RS64 recursive witness source"
    );
    let default = programs::aggregate_dsl::program().unwrap();
    assert_eq!(app.verifier.program().profile.boolean, BooleanBackend::Rs64);
    assert_eq!(
        default.verifier.program().profile.boolean,
        BooleanBackend::Rmfe16
    );
    assert_ne!(app.verifier.program_id(), default.verifier.program_id());

    let (pairs, signatures): (Vec<_>, Vec<_>) = fixture::batch_from(23, 5).into_iter().unzip();
    let left = app.prove_direct(&pairs[..2], &signatures[..2]).unwrap();
    let right = app.prove_direct(&pairs[3..], &signatures[3..]).unwrap();
    let neutral = app.verifier.empty_matrix_pair().unwrap();
    assert_eq!(app.verify(&pairs[..2], &left).unwrap(), neutral);
    assert_eq!(app.verify(&pairs[3..], &right).unwrap(), neutral);
    assert!(default.verify(&pairs[..2], &left).is_err());

    let mixed = [Segment::Child(&left), Segment::Singleton(&signatures[2])];
    assert!(default.prepare_children(&pairs[..3], &mixed).is_err());
    let parent = app.prove(&pairs[..3], &mixed).unwrap();
    assert_ne!(app.verify(&pairs[..3], &parent).unwrap(), neutral);

    // The next level checks the mixed proof itself, including its carried claims.
    let children = [Segment::Child(&parent), Segment::Child(&right)];
    let root = app.prove(&pairs, &children).unwrap();
    app.verify(&pairs, &root).unwrap();
    let mut wrong = pairs.clone();
    wrong.swap(2, 3);
    assert!(app.verify(&wrong, &root).is_err());
    assert!(app.prepare_children(&wrong, &children).is_err());

    let mut corrupted = parent;
    corrupted.proof[0] ^= 1;
    assert!(app.verify(&pairs[..3], &corrupted).is_err());
    let children = [Segment::Child(&corrupted), Segment::Child(&right)];
    assert!(app.prepare_children(&pairs, &children).is_err());
}
