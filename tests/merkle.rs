#![cfg(feature = "prover")]

#[cfg(not(feature = "flock"))]
mod support;

#[test]
fn four_leaf_keccak_tree_public_inputs_and_description_round_trip() {
    let leaves = std::array::from_fn::<_, 4, _>(|i| std::array::from_fn(|j| (32 * i + j) as u8));
    let (program, statement, mut execution, _) = rcs::programs::keccak_merkle::solve(&leaves);
    assert_eq!(statement.counts, vec![4, 2, 1, 7]);
    let json = program.to_json().unwrap();
    let parsed = rcs::Program::from_json(&json).unwrap();
    let verifier = rcs::Verifier::new(&parsed, execution.compiled().domain()).unwrap();
    assert_eq!(program.digest().unwrap(), parsed.digest().unwrap());
    let proof = rcs::prover::prove(&parsed, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &proof).unwrap();
    let mut wrong = statement.clone();
    wrong.read_once[2][0] ^= 1;
    assert!(verifier.verify(&wrong, &proof).is_err());
    let mut wrong = statement;
    wrong.public_input[0] ^= 1;
    assert!(verifier.verify(&wrong, &proof).is_err());
    execution
        .witness_mut::<rcs::prover::witness::DenseWitness>(rcs::prover::witness::Instance {
            component: 2,
            index: 0,
        })
        .words_mut()[0]
        .0 ^= 1;
    let forged = rcs::prover::prove(&parsed, &wrong, &mut execution).unwrap();
    assert!(verifier.verify(&wrong, &forged).is_err());
}

#[cfg(not(feature = "flock"))]
#[test]
fn raw_keccak_component_checks_every_output_lane() {
    use rcs::prover::witness::DenseWitness;
    let input =
        std::array::from_fn::<_, 25, _>(|i| (i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15));
    let mut output = input;
    keccak256::keccak_f(&mut output);
    let component = rcs::programs::keccak::permutation_component();
    let mut witness = DenseWitness::new(output.into_iter().chain(input).collect());
    assert_eq!(component.layers.len(), 24);
    assert!(
        component
            .layers
            .iter()
            .all(|layer| layer.left.len() == 1600)
    );
    assert!(
        support::residuals(&component, &witness)
            .iter()
            .all(|&v| v == 0)
    );
    witness.words_mut()[24].0 ^= 1;
    let errors = support::residuals(&component, &witness)
        .iter()
        .enumerate()
        .filter_map(|(i, &v)| (v != 0).then_some(i))
        .collect::<Vec<_>>();
    assert_eq!(errors, vec![24 * 64]);
}
