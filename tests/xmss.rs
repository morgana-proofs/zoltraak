#![cfg(feature = "prover")]

#[path = "../examples/support/xmss_fixture.rs"]
mod fixture;

use rcs::programs::xmss::{KECCAK_COMPONENTS, XmssProgram};
use rcs::prover::witness::{DenseWitness, Instance};

#[test]
fn xmss_private_signatures_bind_read_once_claims_and_reject_forged_witnesses() {
    parallel::set_num_threads(1);
    let model = XmssProgram::new();
    let (claim, signature) = fixture::fixture("verify_valid_known_answer");
    let (statement, mut execution) = model
        .solve(
            std::slice::from_ref(&claim),
            std::slice::from_ref(&signature),
        )
        .unwrap();
    assert_eq!(statement.public_input, vec![1]);
    assert_eq!(statement.read_once, vec![claim.words()]);
    assert!(statement.initial_ram.is_empty() && statement.final_ram.is_empty());
    assert_eq!(
        KECCAK_COMPONENTS.map(|c| statement.counts[c]).sum::<u32>(),
        186
    );
    let proof = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    rcs::verify(&model.program, &statement, &proof).unwrap();
    let mut wrong = statement.clone();
    wrong.read_once[0][4] ^= 1;
    assert!(rcs::verify(&model.program, &wrong, &proof).is_err());
    let mut wrong = statement.clone();
    wrong.read_once[0][0] ^= 1;
    assert!(rcs::verify(&model.program, &wrong, &proof).is_err());
    execution
        .witness_mut::<DenseWitness>(Instance {
            component: 13,
            index: 0,
        })
        .words_mut()[5]
        .0 ^= 1;
    let forged = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    assert!(rcs::verify(&model.program, &statement, &forged).is_err());

    let mut bytes = signature.to_bytes();
    bytes[4] ^= 1;
    let invalid = lean_xmss::LeanXmssSignature::from_bytes(&bytes);
    assert!(!lean_xmss::verify(
        &lean_xmss::LeanXmssPublicKey::from_bytes(&claim.public_key),
        &claim.message,
        &invalid
    ));
    let (statement, mut execution) = model
        .solve(std::slice::from_ref(&claim), &[invalid])
        .unwrap();
    let proof = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    assert!(rcs::verify(&model.program, &statement, &proof).is_err());

    // All codewords and hash-chain steps stay valid; only the final affine root
    // comparison fails. The zero-provider shortcut must still authenticate it.
    let mut bytes = signature.to_bytes();
    let last = bytes.len() - 1;
    bytes[last] ^= 1;
    let invalid = lean_xmss::LeanXmssSignature::from_bytes(&bytes);
    let (statement, mut execution) = model.solve(&[claim], &[invalid]).unwrap();
    let proof = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    assert!(rcs::verify(&model.program, &statement, &proof).is_err());
}

#[test]
fn xmss_batch_covers_distinct_tree_indices_and_empty_input() {
    parallel::set_num_threads(1);
    let model = XmssProgram::new();
    let (claims, signatures): (Vec<_>, Vec<_>) = fixture::batch(3).into_iter().unzip();
    let (statement, mut execution) = model.solve(&claims, &signatures).unwrap();
    assert_eq!(statement.read_once.len(), 3);
    assert_eq!(
        KECCAK_COMPONENTS.map(|c| statement.counts[c]).sum::<u32>(),
        558
    );
    let proof = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    rcs::verify(&model.program, &statement, &proof).unwrap();
    let (statement, mut execution) = model.solve(&[], &[]).unwrap();
    let proof = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    rcs::verify(&model.program, &statement, &proof).unwrap();
}

#[test]
fn xmss_control_constraints_match_every_upstream_verification_vector() {
    parallel::set_num_threads(1);
    use rcs::description::AffineBit;
    let model = XmssProgram::new();
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/xmss");
    let mut cases = std::fs::read_dir(&directory)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|s| s.starts_with("verify_"))
        .collect::<Vec<_>>();
    cases.sort();
    let evaluate = |row: &AffineBit, bits: &[u8]| {
        row.terms
            .iter()
            .fold(row.constant as u8, |v, &j| v ^ bits[j as usize])
    };
    let mut checked = 0;
    for case in cases {
        let text = std::fs::read_to_string(directory.join(&case).join("data.yaml")).unwrap();
        let expected = text.lines().any(|line| line == "output: true");
        let Ok((claim, signature)) = fixture::decode(&case) else {
            assert!(!expected, "{case}");
            continue;
        };
        let native = lean_xmss::verify(
            &lean_xmss::LeanXmssPublicKey::from_bytes(&claim.public_key),
            &claim.message,
            &signature,
        );
        assert_eq!(native, expected, "native {case}");
        let (_, execution) = model.solve(&[claim], &[signature]).unwrap();
        let mut satisfied = true;
        for (component, state) in model
            .program
            .components
            .iter()
            .zip(&execution.components)
            .take(KECCAK_COMPONENTS.start)
        {
            for witness in &state.instances {
                let input = witness
                    .words()
                    .iter()
                    .flat_map(|w| (0..64).map(move |i| (w.0 >> i & 1) as u8))
                    .collect::<Vec<_>>();
                let mut bits = component
                    .initial
                    .iter()
                    .map(|r| evaluate(r, &input))
                    .collect::<Vec<_>>();
                for layer in &component.layers {
                    bits = layer
                        .left
                        .iter()
                        .zip(&layer.right)
                        .zip(&layer.add)
                        .map(|((a, b), c)| {
                            (evaluate(a, &bits) & evaluate(b, &bits)) ^ evaluate(c, &bits)
                        })
                        .collect();
                }
                bits.extend(input);
                satisfied &= component.residual.iter().all(|r| evaluate(r, &bits) == 0);
            }
        }
        assert_eq!(satisfied, expected, "RCS control predicates {case}");
        checked += 1;
    }
    assert!(
        checked >= 30,
        "expected the complete full-length upstream verification corpus"
    );
}
