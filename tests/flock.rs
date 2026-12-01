#![cfg(all(feature = "flock", feature = "prover"))]

use rcs::compiler::{ComponentBuilder, Word};
use rcs::prover::{CompiledProgram, Execution, witness::DenseWitness};
use rcs::{Program, Statement};

#[test]
fn flock_binds_local_checks_and_ports() {
    let mut entry = ComponentBuilder::new(0, 3);
    let args = [Word(0), Word(1), Word(2)];
    for _ in 0..3 {
        entry.call(1, &args);
    }
    entry.assert_zero(Word(0).bits().bit(1));
    let product = entry.product(Word(0).bits().bit(0), Word(0).bits().bit(2));
    entry.assert_zero(product.xor(rcs::description::AffineBit::constant(true)));
    entry.assert_zero(Word(1).bits().bit(0).xor(Word(2).bits().bit(0)));
    let entry = entry.finish();
    let zero_row = &entry.component.layers[0];
    assert!(!zero_row.left[1].constant && zero_row.left[1].terms.is_empty());
    assert!(!zero_row.right[1].constant && zero_row.right[1].terms.is_empty());
    assert_eq!(zero_row.add[1].terms, vec![1]);
    let child = ComponentBuilder::new(1, 3).finish();
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![entry.component.clone(), child.component.clone()],
    };
    let statement = Statement {
        counts: vec![1, 3],
        public_input: vec![5, 7, 11],
        initial_ram: Vec::new(),
        final_ram: Vec::new(),
        read_once: Vec::new(),
        log_inv_rate: 1,
    };

    let execution_for = |program: &Program| {
        let mut execution =
            Execution::new(&CompiledProgram::new(program, program.digest().unwrap()));
        let mut frame = entry.witness.allocate(&statement.public_input);
        entry.witness.complete(&mut frame);
        execution.spawn(0, DenseWitness::new(frame));
        for _ in 0..3 {
            let mut frame = child.witness.allocate(&statement.public_input);
            child.witness.complete(&mut frame);
            execution.spawn(1, DenseWitness::new(frame));
        }
        execution
    };

    let mut execution = execution_for(&program);
    let proof = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    rcs::Verifier::new(&program, program.digest().unwrap())
        .unwrap()
        .verify(&statement, &proof)
        .unwrap();
    let mut corrupt = proof.clone();
    let middle = corrupt.stream.len() / 2;
    corrupt.stream[middle] += rcs::transcript::ONE;
    assert!(
        rcs::Verifier::new(&program, program.digest().unwrap())
            .unwrap()
            .verify(&statement, &corrupt)
            .is_err()
    );

    // Preserve call tuples while violating the entry's single-bit zero check.
    let mut invalid = execution_for(&program);
    for (component, count) in [(0, 1), (1, 3)] {
        for index in 0..count {
            let witness = invalid
                .witness_mut::<DenseWitness>(rcs::prover::witness::Instance { component, index });
            witness.words_mut()[0].0 ^= 2;
        }
    }
    let mut invalid_statement = statement.clone();
    invalid_statement.public_input[0] ^= 2;
    if let Ok(forged) = rcs::prover::prove(&program, &invalid_statement, &mut invalid) {
        assert!(
            rcs::Verifier::new(&program, program.digest().unwrap())
                .unwrap()
                .verify(&invalid_statement, &forged)
                .is_err()
        );
    }

    // Constant-one pinning must reject an otherwise self-consistent all-zero row.
    let mut invalid = execution_for(&program);
    let constant = program.components[1].layers[0]
        .left
        .iter()
        .zip(&program.components[1].layers[0].right)
        .position(|(a, b)| a.constant && a.terms.is_empty() && b.constant && b.terms.is_empty())
        .unwrap();
    let witness = invalid.witness_mut::<DenseWitness>(rcs::prover::witness::Instance {
        component: 1,
        index: 0,
    });
    witness.words_mut()[constant / 64].0 &= !(1 << (constant % 64));
    if let Ok(forged) = rcs::prover::prove(&program, &statement, &mut invalid) {
        assert!(
            rcs::Verifier::new(&program, program.digest().unwrap())
                .unwrap()
                .verify(&statement, &forged)
                .is_err()
        );
    }

    let mut changed = statement.clone();
    changed.public_input[2] ^= 1;
    assert!(
        rcs::Verifier::new(&program, program.digest().unwrap())
            .unwrap()
            .verify(&changed, &proof)
            .is_err()
    );
}

#[test]
fn extracted_components_have_flat_checks_and_valid_witnesses() {
    use rcs::description::AffineBit;

    let leaves = std::array::from_fn::<_, 4, _>(|i| [i as u8; 32]);
    let (program, statement, execution, _) = rcs::programs::keccak_merkle::solve(&leaves);
    execution.compiled().layout(&statement).unwrap();
    let eval = |row: &AffineBit, words: &[primitives::field::F64]| {
        row.terms.iter().fold(row.constant, |value, &j| {
            value ^ (words[j as usize / 64].0 >> (j % 64) & 1 != 0)
        })
    };
    for (component, state) in program.components.iter().zip(&execution.components) {
        assert_eq!(component.layers.len(), 1);
        assert_eq!(
            component.initial.len(),
            component.witness_words as usize * 64
        );
        for (j, row) in component.initial.iter().enumerate() {
            assert!(!row.constant);
            assert_eq!(row.terms, vec![j as u32]);
        }
        let layer = &component.layers[0];
        for (index, row) in layer.add.iter().enumerate() {
            assert!(!row.constant);
            assert_eq!(row.terms, vec![index as u32]);
        }
        for witness in &state.instances {
            assert_eq!(witness.words().len(), component.witness_words as usize);
            for j in 0..layer.left.len() {
                assert_eq!(
                    eval(&layer.left[j], witness.words()) & eval(&layer.right[j], witness.words()),
                    eval(&layer.add[j], witness.words()),
                    "constraint {j}"
                );
            }
        }
    }
    // Flipping a claimed permutation output must violate the flat constraints.
    let component = program.components.last().unwrap();
    let mut words = execution.components.last().unwrap().instances[0]
        .words()
        .to_vec();
    words[0].0 ^= 1;
    let layer = &component.layers[0];
    assert!((0..layer.left.len()).any(|j| {
        (eval(&layer.left[j], &words) & eval(&layer.right[j], &words))
            != eval(&layer.add[j], &words)
    }));

    let xmss = rcs::programs::xmss::program();
    assert!(xmss.components.iter().all(|c| c.layers.len() == 1));
}
