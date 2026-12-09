#![cfg(feature = "prover")]
#[path = "../examples/support/xmss_fixture.rs"]
mod fixture;
#[path = "../examples/programs/mod.rs"]
mod programs;

use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use rcs::programs::xmss_1_layer::Claim;

#[test]
fn compiled_frames_match_upstream_v3() {
    parallel::set_num_threads(2);
    let app = programs::xmss_single::program().unwrap();
    assert_eq!(
        app.signature_witness_source().unwrap(),
        include_str!("../.local/witness/src/xmss_1_layer.rs")
    );
    assert_eq!(
        app.batch_witness_source().unwrap(),
        include_str!("../.local/witness/src/xmss_batch.rs")
    );
    let (claims, sigs): (Vec<_>, Vec<_>) = fixture::batch_from(3, 3).into_iter().unzip();
    let grouped = app.prepare_grouped().unwrap();
    for n in [0, 1, 3] {
        let (st, frames) = app.solve_frames(&claims[..n], &sigs[..n]).unwrap();
        assert_eq!(st.counts.last().copied(), Some(100 * n as u32));
        assert_eq!(frames.last().map(Vec::len), Some(100 * n));
        let interpreted = app.solve_frames_interpreted(&claims[..n], &sigs[..n]).unwrap();
        let scheduled = grouped.solve_frames(&claims[..n], &sigs[..n]).unwrap();
        assert_eq!(interpreted, scheduled);
        assert_eq!((st, frames), scheduled);
    }
    let (claim, sig) = fixture::known_answer();
    let check = |claim: Claim, sig: LeanXmssSignature, expected: bool, name: &str| {
        assert_eq!(
            lean_xmss::verify(
                &LeanXmssPublicKey::from_bytes(&claim.public_key),
                &claim.message,
                &sig
            ),
            expected,
            "native {name}"
        );
        let (st, h, w) = app.solve(&[claim], &[sig]).unwrap();
        let proof = app.verifier.prove_owned(&st, &h, w).unwrap();
        assert_eq!(
            app.verifier.verify(&st, &h, &proof).is_ok(),
            expected,
            "RCS {name}"
        );
    };
    check(claim, sig, true, "known answer");
    for line in include_str!("fixtures/xmss_1_layer/known_answer_rejects.hex").lines() {
        let [name, pk, msg, sig]: [&str; 4] = line
            .split_whitespace()
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        check(
            Claim {
                public_key: fixture::unhex(pk),
                message: fixture::unhex(msg),
            },
            LeanXmssSignature::from_bytes(&fixture::unhex(sig)),
            false,
            name,
        );
    }
}
