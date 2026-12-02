#![cfg(feature = "prover")]

#[path = "../examples/support/xmss_fixture.rs"]
mod fixture;

use rcs::programs::xmss::{COMPONENT_NAMES, KECCAK_COMPONENTS, XmssProgram};
use rcs::prover::witness::{DenseWitness, Instance};

#[test]
fn xmss_private_signatures_bind_read_once_claims_and_reject_forged_witnesses() {
    parallel::set_num_threads(1);
    let model = XmssProgram::new();
    let (claim, signature) = fixture::fixture("verify_valid_known_answer");
    let verifier = rcs::Verifier::new(&model.program, model.domain()).unwrap();
    let (statement, mut execution) = model
        .solve(
            std::slice::from_ref(&claim),
            std::slice::from_ref(&signature),
        )
        .unwrap();
    #[cfg(feature = "flock")]
    for (id, state) in execution.components.iter().enumerate() {
        for witness in &state.instances {
            assert!(
                witness.check_operands().is_some(),
                "component {id} must retain its operands"
            );
        }
    }
    assert_eq!(statement.public_input, vec![1]);
    assert_eq!(statement.read_once, vec![claim.words()]);
    assert!(statement.initial_ram.is_empty() && statement.final_ram.is_empty());
    assert_eq!(statement.counts[KECCAK_COMPONENTS].iter().sum::<u32>(), 186);
    let block = COMPONENT_NAMES
        .iter()
        .position(|&name| name == "wots_block")
        .unwrap();
    assert_eq!(statement.counts[block], 16);
    #[cfg(not(feature = "flock"))]
    assert!(verifier.layout(&statement).unwrap().words <= 32768);
    // Even a single signature reuses every substantial component. In
    // particular no controller embeds all 58 chains or eight sponge states.
    #[cfg(not(feature = "flock"))]
    for (component, &count) in model.program.components.iter().zip(&statement.counts) {
        assert!(component.witness_words <= 128);
        if count < 16 {
            assert!(
                component
                    .layers
                    .iter()
                    .all(|layer| layer.left.len() <= 2048)
            );
        }
    }
    let proof = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &proof).unwrap();
    let mut wrong = statement.clone();
    wrong.read_once[0][4] ^= 1;
    assert!(verifier.verify(&wrong, &proof).is_err());
    let mut wrong = statement.clone();
    wrong.read_once[0][0] ^= 1;
    assert!(verifier.verify(&wrong, &proof).is_err());
    #[cfg(feature = "flock")]
    {
        let instance = Instance {
            component: KECCAK_COMPONENTS.start,
            index: 0,
        };
        // Preserve the actual input, all chi products and the digest while
        // changing short mode to full mode. Local Keccak checks remain valid;
        // only authentication of the zero trailing mode word rejects this.
        let words = execution.witness_mut::<DenseWitness>(instance).words_mut();
        words[64].0 ^= 2;
        words[16].0 ^= 1 << 63;
        let forged = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
        assert!(verifier.verify(&statement, &forged).is_err());
        let words = execution.witness_mut::<DenseWitness>(instance).words_mut();
        words[64].0 ^= 2;
        words[16].0 ^= 1 << 63;
    }
    execution
        .witness_mut::<DenseWitness>(Instance {
            component: KECCAK_COMPONENTS.start,
            index: 0,
        })
        .words_mut()[9]
        .0 ^= 1;
    let forged = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    assert!(verifier.verify(&statement, &forged).is_err());

    // The full-state result is authenticated through a separate ordinary-call
    // port. Keep its Keccak input/output valid, but change the routing token.
    execution
        .witness_mut::<DenseWitness>(Instance {
            component: KECCAK_COMPONENTS.start,
            index: 0,
        })
        .words_mut()[9]
        .0 ^= 1;
    #[cfg(feature = "flock")]
    let token_word = 27;
    #[cfg(not(feature = "flock"))]
    let token_word = 2;
    execution
        .witness_mut::<DenseWitness>(Instance {
            component: COMPONENT_NAMES
                .iter()
                .position(|&name| name == "keccak_full")
                .unwrap(),
            index: 0,
        })
        .words_mut()[token_word]
        .0 ^= 1;
    let forged = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    assert!(verifier.verify(&statement, &forged).is_err());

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
    assert!(verifier.verify(&statement, &proof).is_err());

    // All codewords and hash-chain steps stay valid; only the final affine root
    // comparison fails. The zero-provider shortcut must still authenticate it.
    let mut bytes = signature.to_bytes();
    let last = bytes.len() - 1;
    bytes[last] ^= 1;
    let invalid = lean_xmss::LeanXmssSignature::from_bytes(&bytes);
    let (statement, mut execution) = model.solve(&[claim], &[invalid]).unwrap();
    let proof = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    assert!(verifier.verify(&statement, &proof).is_err());
}

#[test]
fn xmss_batch_covers_distinct_tree_indices_and_empty_input() {
    parallel::set_num_threads(1);
    let model = XmssProgram::new();
    let (claims, signatures): (Vec<_>, Vec<_>) = fixture::batch_from(0, 3).into_iter().unzip();
    let verifier = rcs::Verifier::new(&model.program, model.domain()).unwrap();
    let (statement, mut execution) = model.solve(&claims, &signatures).unwrap();
    assert_eq!(statement.read_once.len(), 3);
    assert_eq!(
        KECCAK_COMPONENTS.map(|c| statement.counts[c]).sum::<u32>(),
        558
    );
    let proof = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &proof).unwrap();
    let (statement, mut execution) = model.solve(&[], &[]).unwrap();
    let proof = rcs::prover::prove(&model.program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &proof).unwrap();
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
        let (statement, execution) = model.solve(&[claim], &[signature]).unwrap();
        let mut ports = std::collections::BTreeMap::<Vec<u64>, i32>::new();
        let mut add_port = |mut port: Vec<u64>, sign| {
            // Tuple fingerprints identify trailing zero extensions.
            while port.last() == Some(&0) {
                port.pop();
            }
            *ports.entry(port).or_default() += sign;
        };
        add_port(
            [
                vec![0, u64::from(model.program.entry)],
                statement.public_input.clone(),
            ]
            .concat(),
            1,
        );
        for (address, cell) in statement.read_once.iter().enumerate() {
            add_port([vec![2, address as u64], cell.clone()].concat(), 1);
        }
        for (component, state) in model.program.components.iter().zip(&execution.components) {
            for witness in &state.instances {
                let words = witness.words().iter().map(|w| w.0).collect::<Vec<_>>();
                for (tuples, sign) in [(&component.left, 1), (&component.right, -1)] {
                    for tuple in tuples {
                        add_port(
                            tuple.iter().map(|source| source.evaluate(&words)).collect(),
                            sign,
                        );
                    }
                }
            }
        }
        assert!(
            ports.values().all(|&multiplicity| multiplicity == 0),
            "RCS call and state joins {case}"
        );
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
        // Check every shared hash frame against native Keccak as well as the
        // control predicates. This covers both message lengths, all chain
        // addresses, path ordering, and every leaf block in the whole corpus.
        for id in KECCAK_COMPONENTS {
            for witness in &execution.components[id].instances {
                let words = witness.words();
                let output = if model.program.components[id].relation
                    == rcs::description::LocalRelation::KeccakF1600
                {
                    32
                } else {
                    0
                };
                #[cfg(not(feature = "flock"))]
                let mut state = std::array::from_fn::<_, 25, _>(|i| words[25 + i].0);
                #[cfg(feature = "flock")]
                let mut state = {
                    let raw = words.iter().map(|v| v.0).collect::<Vec<_>>();
                    std::array::from_fn(|i| {
                        rcs::programs::keccak::permutation_input_sources()[i].evaluate(&raw)
                    })
                };
                keccak256::keccak_f(&mut state);
                let len = 25;
                assert!(
                    state[..len]
                        .iter()
                        .zip(&words[output..output + len])
                        .all(|(&a, b)| a == b.0),
                    "shared Keccak frame {id}: {case}"
                );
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
