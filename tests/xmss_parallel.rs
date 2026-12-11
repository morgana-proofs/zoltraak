#![cfg(feature = "prover")]

#[path = "../examples/support/xmss_legacy_fixture.rs"]
mod fixture;
#[path = "../examples/programs/mod.rs"]
mod programs;

use rcs::programs::xmss_legacy::XmssProgram;

#[test]
fn dsl_batches_visit_the_same_components_and_permutations() {
    parallel::set_num_threads(4);
    let reference = XmssProgram::new().unwrap();
    let dsl = programs::xmss_legacy::program().unwrap();
    let (claims, signatures): (Vec<_>, Vec<_>) = fixture::batch_from(51, 17).into_iter().unzip();
    let perm = reference
        .program
        .components
        .iter()
        .position(|c| c.is_keccak())
        .unwrap();
    for n in [0, 1, 5, 16, 17] {
        let (expected, mut reference_rows) = reference
            .solve_frames(&claims[..n], &signatures[..n])
            .unwrap();
        let (statement, mut rows) = dsl.solve_frames(&claims[..n], &signatures[..n]).unwrap();
        assert_eq!(statement, expected);
        let (header, words) =
            rcs::verifier::pack_frames(dsl.verifier.program(), &rows, vec![]).unwrap();
        rows[perm].sort_unstable();
        reference_rows[perm].sort_unstable();
        assert_eq!(rows[perm], reference_rows[perm]);
        if n == 0 || n == 17 {
            let proof = dsl.verifier.prove(&statement, &header, &words).unwrap();
            dsl.verifier.verify(&statement, &header, &proof).unwrap();
            if n > 0 {
                let mut wrong = statement;
                wrong.read_once[n - 1][4] ^= 1;
                assert!(dsl.verifier.verify(&wrong, &header, &proof).is_err());
            }
        }
    }
}
#[test]
fn signature_jobs_preserve_component_prefixes_and_bind_the_entire_batch() {
    parallel::set_num_threads(4);
    let model = XmssProgram::new().unwrap();
    let (claims, signatures): (Vec<_>, Vec<_>) = fixture::batch_from(0, 6).into_iter().unzip();
    let (statement, frames) = model.solve_frames(&claims, &signatures).unwrap();
    for n in [0, 1, 5] {
        let (prefix, rows) = model.solve_frames(&claims[..n], &signatures[..n]).unwrap();
        assert_eq!(&prefix.counts[..3], &[1, n as u32, 1]);
        for (small, large) in rows.iter().zip(&frames).skip(3) {
            assert!(large.starts_with(small));
        }
    }
    let (header, words) =
        rcs::verifier::pack_frames(model.verifier.program(), &frames, vec![]).unwrap();
    let proof = model.verifier.prove(&statement, &header, &words).unwrap();
    model.verifier.verify(&statement, &header, &proof).unwrap();
    let mut wrong = statement;
    wrong.read_once[5][4] ^= 1;
    assert!(model.verifier.verify(&wrong, &header, &proof).is_err());
}
