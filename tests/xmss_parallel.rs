#![cfg(feature = "prover")]

#[path = "../examples/support/xmss_fixture.rs"]
mod fixture;

use rcs::programs::xmss::XmssProgram;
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
