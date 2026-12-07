#![cfg(feature = "prover")]
#[allow(dead_code)]
#[path = "../examples/support/xmss_legacy_fixture.rs"]
mod fixture;
#[path = "../examples/programs/mod.rs"]
mod programs;
use rcs::programs::xmss_legacy::Claim;

#[test]
fn xmss_proofs_match_the_upstream_verification_vectors() {
    parallel::set_num_threads(1);
    let model = programs::xmss_legacy_reference::program().unwrap();
    check_vectors(&model.verifier, |c, s| model.solve(c, s).unwrap());
}

#[test]
fn dsl_xmss_proofs_match_the_upstream_verification_vectors() {
    parallel::set_num_threads(1);
    let model = programs::xmss_legacy::program().unwrap();
    check_vectors(&model.verifier, |c, s| model.solve(c, s).unwrap());
}

fn check_vectors(
    verifier: &rcs::Verifier,
    solve: impl Fn(
        &[Claim],
        &[lean_xmss_legacy::LeanXmssSignature],
    ) -> (rcs::Statement, rcs::verifier::Header, Vec<u64>),
) {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/xmss");
    let mut cases = std::fs::read_dir(&directory)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|s| s.starts_with("verify_"))
        .collect::<Vec<_>>();
    cases.sort();
    let mut checked = 0;
    for case in cases {
        let text = std::fs::read_to_string(directory.join(&case).join("data.yaml")).unwrap();
        let expected = text.lines().any(|line| line == "output: true");
        let Ok((claim, signature)) = fixture::decode(&case) else {
            assert!(!expected, "{case}");
            continue;
        };
        let native = lean_xmss_legacy::verify(
            &lean_xmss_legacy::LeanXmssPublicKey::from_bytes(&claim.public_key),
            &claim.message,
            &signature,
        );
        assert_eq!(native, expected, "native {case}");
        let (statement, header, words) = solve(&[claim], &[signature]);
        let proof = verifier.prove(&statement, &header, &words).unwrap();
        assert_eq!(
            verifier.verify(&statement, &header, &proof).is_ok(),
            expected,
            "{case}"
        );
        checked += 1;
    }
    assert!(
        checked >= 30,
        "expected the full-length XMSS verification corpus"
    );
}
