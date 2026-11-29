use keccak_layout_experiment as exp;

#[test]
fn both_layouts_verify_complete_permutations_and_reject_forgery() {
    parallel::set_num_threads(1);
    for n in [1, 3, 10, 11, 12, 13, 14, 15, 16, 17, 65, 257, 513] {
        let (inputs, outputs) = exp::fixtures(n, 0x123456 + n as u64);
        let statement = exp::protocol::fixture_digest(&inputs, &outputs);
        let cache = exp::native::Cache::generate(&inputs);
        let mut scratch = exp::flat::Scratch::new(n);
        let proof = exp::flat::prove(&cache, &inputs, &outputs, statement, &mut scratch);
        exp::verify::flat(&inputs, &outputs, &proof).unwrap();
        let baseline = exp::baseline::Cache::generate(&inputs, 24);
        let reference = exp::baseline::prove(&baseline, &outputs, statement);
        exp::baseline::verify(&inputs, &outputs, &reference, 24).unwrap();
        if n == 3 {
            for j in [
                0,
                25,
                50,
                125,
                proof.stream.len() / 2,
                proof.stream.len() - 1,
            ] {
                let mut changed = proof.clone();
                changed.stream[j] += verifier::E::new(1, 0);
                assert!(
                    exp::verify::flat(&inputs, &outputs, &changed).is_err(),
                    "changed scalar{j}"
                );
            }
            let mut truncated = proof.clone();
            truncated.stream.pop();
            assert!(exp::verify::flat(&inputs, &outputs, &truncated).is_err());
            let mut changed = outputs.clone();
            changed[1][7] ^= 1;
            let invalid = exp::flat::prove(
                &cache,
                &inputs,
                &changed,
                exp::protocol::fixture_digest(&inputs, &changed),
                &mut scratch,
            );
            assert!(exp::verify::flat(&inputs, &changed, &invalid).is_err());
            let mut cache = cache;
            cache.state_mut(13, 1)[9] ^= 1;
            let invalid = exp::flat::prove(&cache, &inputs, &outputs, statement, &mut scratch);
            assert!(exp::verify::flat(&inputs, &outputs, &invalid).is_err());
        }
    }
}

#[test]
fn default_leanvm_segmentation_is_a_verified_secondary_reference() {
    parallel::set_num_threads(1);
    let (inputs, outputs) = exp::fixtures(3, 321);
    let statement = exp::protocol::fixture_digest(&inputs, &outputs);
    let cache = exp::baseline::Cache::generate(&inputs, 12);
    let proof = exp::baseline::prove(&cache, &outputs, statement);
    exp::baseline::verify(&inputs, &outputs, &proof, 12).unwrap();
}
