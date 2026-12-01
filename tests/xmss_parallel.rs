#![cfg(all(feature = "prover", not(feature = "flock")))]

#[path = "../examples/support/xmss_fixture.rs"]
mod fixture;

use rcs::programs::xmss::{KECCAK_COMPONENTS, XmssProgram};

#[test]
fn signature_jobs_preserve_component_prefixes_and_bind_the_entire_batch() {
    parallel::set_num_threads(4);
    parallel::init();
    let (claims, signatures): (Vec<_>, Vec<_>) = fixture::batch_from(17, 17).into_iter().unzip();
    let model = XmssProgram::new();
    let verifier = rcs::Verifier::new(&model.program, model.domain()).unwrap();
    let (statement, mut execution) = model.solve(&claims, &signatures).unwrap();
    assert_eq!(&statement.counts[KECCAK_COMPONENTS], &[186 * 17]);
    assert_eq!(
        statement.read_once,
        claims.iter().map(|c| c.words()).collect::<Vec<_>>()
    );
    for n in [0, 1, 5] {
        let (prefix, mut prefix_execution) = model.solve(&claims[..n], &signatures[..n]).unwrap();
        assert_eq!(prefix.counts[0], 1);
        assert_eq!(prefix.counts[1], n as u32);
        assert_eq!(prefix.counts[2], 1);
        // Batch-controller witnesses depend on the batch size. Every other
        // component must retain its original per-signature instance order,
        // even when worker scheduling and the batch suffix change.
        for (c, (small, large)) in prefix_execution
            .components
            .iter()
            .zip(&execution.components)
            .enumerate()
            .skip(3)
        {
            assert!(small.instances.len() <= large.instances.len());
            for (i, (a, b)) in small.instances.iter().zip(&large.instances).enumerate() {
                assert_eq!(
                    a.words(),
                    b.words(),
                    "component {c}, instance {i}, prefix {n}"
                );
            }
        }
        if n == 0 {
            let proof = rcs::prover::prove(&model.program, &prefix, &mut prefix_execution).unwrap();
            verifier.verify(&prefix, &proof).unwrap();
        }
    }
    let proof = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &proof).unwrap();
    let mut wrong = statement;
    wrong.read_once[5][4] ^= 1;
    assert!(verifier.verify(&wrong, &proof).is_err());
}
