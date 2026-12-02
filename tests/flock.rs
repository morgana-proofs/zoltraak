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
fn extracted_components_have_declared_relations_and_valid_witnesses() {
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
        if component.relation == rcs::description::LocalRelation::KeccakF1600 {
            assert_eq!(component.witness_words, 671);
            assert!(
                component.layers.is_empty()
                    && component.initial.is_empty()
                    && component.residual.is_empty()
            );
            for witness in &state.instances {
                let ab = witness.check_operands().expect("native retained operands");
                for (i, word) in witness.words().iter().enumerate() {
                    assert_eq!(ab[0][i] & ab[1][i], word.0);
                }
                let mut output: [u64; 25] = std::array::from_fn(|i| witness.words()[i].0);
                keccak256::keccak_f(&mut output);
                assert_eq!(output, std::array::from_fn(|i| witness.words()[32 + i].0));
            }
            continue;
        }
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
            let ab = witness
                .check_operands()
                .expect("built-in witness retains operands");
            for (side, rows) in [&layer.left, &layer.right].into_iter().enumerate() {
                for (bit, row) in rows.iter().enumerate() {
                    assert_eq!(
                        (ab[side][bit / 64] >> (bit % 64)) & 1 != 0,
                        eval(row, witness.words())
                    );
                }
            }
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
    let xmss = rcs::programs::xmss::program();
    assert!(
        xmss.components
            .iter()
            .all(|c| c.layers.len() == 1
                || c.relation == rcs::description::LocalRelation::KeccakF1600)
    );
}

#[test]
fn compact_keccak_rejects_corrupted_inputs_outputs_products_padding_and_zero_witness() {
    let leaves = [[7u8; 32], [19u8; 32]];
    for mutation in [Some(0), Some(32), Some(65), Some(664), Some(64), None] {
        let (program, statement, mut execution, _) = rcs::programs::keccak_merkle::solve(&leaves);
        let component = program.components.len() - 1;
        let witness = execution.witness_mut::<DenseWitness>(rcs::prover::witness::Instance {
            component,
            index: 0,
        });
        if let Some(word) = mutation {
            witness.words_mut()[word].0 ^= 1;
        } else {
            witness.words_mut().fill(primitives::field::F64::ZERO);
        }
        if let Ok(proof) = rcs::prover::prove(&program, &statement, &mut execution) {
            assert!(
                rcs::Verifier::new(&program, program.digest().unwrap())
                    .unwrap()
                    .verify(&statement, &proof)
                    .is_err(),
                "mutation {mutation:?}"
            );
        }
    }
    let (mut program, _, _, _) = rcs::programs::keccak_merkle::solve(&leaves);
    let native = program.components.last_mut().unwrap();
    native.witness_words -= 1;
    assert!(program.validate().is_err());
}

#[test]
fn flock_field_rcs_binds_ram_boundaries_and_high_word_bits() {
    let mut builder = ComponentBuilder::new(0, 2);
    let address = builder.allocate_bits(32);
    let previous = builder.allocate_bits(32);
    let read = builder.allocate_word();
    let write = builder.allocate_word();
    let t1 = builder.ram_access(Word(0).low32(), previous, address, &[read], &[write]);
    let t2 = builder.ram_read(t1, t1, address, &[write]);
    for i in 0..32 {
        builder.assert_zero(t2.bit(i).xor(Word(1).low32().bit(i)));
    }
    let compiled = builder.finish();
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![compiled.component],
    };
    let statement = Statement {
        counts: vec![1],
        public_input: vec![0, 2],
        initial_ram: vec![vec![0x8000000000000007]],
        final_ram: vec![vec![0xfedcba9876543210]],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let mut words = compiled.witness.allocate(&statement.public_input);
    address.write(&mut words, 0);
    previous.write(&mut words, 0);
    words[read.0 as usize] = statement.initial_ram[0][0];
    words[write.0 as usize] = statement.final_ram[0][0];
    compiled.witness.complete(&mut words);
    let domain = program.digest().unwrap();
    let mut execution = Execution::new(&CompiledProgram::new(&program, domain));
    execution.final_times = vec![2];
    execution.spawn(0, DenseWitness::new(words));
    let proof = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    let verifier = rcs::Verifier::new(&program, domain).unwrap();
    verifier.verify(&statement, &proof).unwrap();
    for initial in [true, false] {
        let mut wrong = statement.clone();
        if initial {
            wrong.initial_ram[0][0] ^= 1 << 63;
        } else {
            wrong.final_ram[0][0] ^= 1 << 63;
        }
        assert!(verifier.verify(&wrong, &proof).is_err());
    }
}

#[test]
fn rcs_challenge_arithmetic_is_exactly_flocks_ghash_field() {
    use flock_core::field::F128 as A;
    for i in 0..32u64 {
        let a = A::new(
            i.wrapping_mul(0xfedcba987654321),
            i.wrapping_mul(0x123456789abcdef),
        );
        let b = A::new(
            i.wrapping_mul(0xcafebabe) + 3,
            i.wrapping_mul(0xdeadbeef) + 7,
        );
        let ea = rcs::E::new(a.lo, a.hi);
        let eb = rcs::E::new(b.lo, b.hi);
        let pa = primitives::field::F128::new(a.lo, a.hi);
        let pb = primitives::field::F128::new(b.lo, b.hi);
        let product = a * b;
        assert_eq!(ea * eb, rcs::E::new(product.lo, product.hi));
        assert_eq!((pa * pb).to_limbs(), [product.lo, product.hi]);
        let square = a.square();
        assert_eq!(ea.square(), rcs::E::new(square.lo, square.hi));
        let inverse = a.inv();
        assert_eq!(ea.inv(), rcs::E::new(inverse.lo, inverse.hi));
        for word in [0, 1, 1 << 63, u64::MAX] {
            let packed = primitives::field::F128::from(primitives::field::F64(word));
            assert_eq!(
                rcs::E::from(rcs::K(word)),
                rcs::E::new(packed.c0, packed.c1)
            );
        }
    }
}

#[test]
fn compact_keccak_cannot_fake_public_output_even_with_matching_call_tuples() {
    use primitives::field::F64;
    let (_, _, reference, _) = rcs::programs::keccak_merkle::solve(&[[7u8; 32], [19u8; 32]]);
    let words = reference.components.last().unwrap().instances[0]
        .words()
        .to_vec();
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![rcs::programs::keccak::callable_component(0)],
    };
    let verifier = rcs::Verifier::new(&program, program.digest().unwrap()).unwrap();
    for invalid in [false, true] {
        let mut words = words.clone();
        if invalid {
            words[32].0 ^= 1;
        }
        let mut statement = Statement {
            counts: vec![1],
            public_input: vec![],
            initial_ram: vec![],
            final_ram: vec![],
            read_once: vec![],
            log_inv_rate: 1,
        };
        statement.public_input = words[32..57]
            .iter()
            .chain(&words[..25])
            .map(|v| v.0)
            .collect();
        let mut execution =
            Execution::new(&CompiledProgram::new(&program, program.digest().unwrap()));
        // No cached operands: the native maps must read this exact supplied witness.
        execution.spawn(
            0,
            DenseWitness::new(words.iter().map(|v: &F64| v.0).collect()),
        );
        let proof = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
        assert_eq!(verifier.verify(&statement, &proof).is_ok(), !invalid);
    }
}
