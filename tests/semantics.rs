#![cfg(all(feature = "prover", not(feature = "flock")))]

const DOMAIN: rcs::Digest = rcs::Digest([2; 32]);

use rcs::compiler::{ComponentBuilder, Word};
use rcs::prover::{Execution, witness::DenseWitness};
use rcs::{Program, Statement};

#[test]
fn read_once_inputs_non_power_of_two_counts_and_unknown_call_ids() {
    let mut entry = ComponentBuilder::new(0, 0);
    for _ in 0..3 {
        entry.call(1, &[]);
    }
    let entry = entry.finish();
    let mut reader = ComponentBuilder::new(1, 0);
    let address = reader.allocate_word();
    let value = reader.allocate_word();
    reader.read_once(address, &[value]);
    let reader = reader.finish();
    let p = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![entry.component, reader.component],
    };
    let s = Statement {
        counts: vec![1, 3],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![vec![7], vec![11], vec![13]],
        log_inv_rate: 1,
    };
    let verifier = rcs::Verifier::new(&p, DOMAIN).unwrap();
    let mut execution = Execution::new(&rcs::prover::CompiledProgram::new(&p, DOMAIN));
    let mut args = entry.witness.allocate(&[]);
    entry.witness.complete(&mut args);
    execution.spawn(0, DenseWitness::new(args));
    for (i, v) in [7, 11, 13].into_iter().enumerate() {
        let mut words = reader.witness.allocate(&[]);
        words[address.0 as usize] = i as u64;
        words[value.0 as usize] = v;
        reader.witness.complete(&mut words);
        execution.spawn(1, DenseWitness::new(words));
    }
    let proof = rcs::prover::prove(&p, &s, &mut execution).unwrap();
    verifier.verify(&s, &proof).unwrap();
    let mut missing = p.clone();
    missing.components[0].left[0][1] = rcs::description::WordSource::Constant(u64::MAX);
    let invalid = rcs::prover::prove(&missing, &s, &mut execution).unwrap();
    assert!(
        rcs::Verifier::new(&missing, DOMAIN)
            .unwrap()
            .verify(&s, &invalid)
            .is_err()
    );
    let words = execution
        .witness_mut::<DenseWitness>(rcs::prover::witness::Instance {
            component: 1,
            index: 1,
        })
        .words_mut();
    words[address.0 as usize].0 = 0;
    words[value.0 as usize].0 = 7;
    let duplicate = rcs::prover::prove(&p, &s, &mut execution).unwrap();
    assert!(verifier.verify(&s, &duplicate).is_err());
    let mut changed = s.clone();
    changed.read_once[0][0] ^= 1;
    assert!(verifier.verify(&changed, &proof).is_err());
}

#[test]
fn spice_coupled_access_read_and_temporal_handoff() {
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
    let p = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![compiled.component],
    };
    let s = Statement {
        counts: vec![1],
        public_input: vec![0, 2],
        initial_ram: vec![vec![7]],
        final_ram: vec![vec![9]],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let mut words = compiled.witness.allocate(&s.public_input);
    address.write(&mut words, 0);
    previous.write(&mut words, 0);
    words[read.0 as usize] = 7;
    words[write.0 as usize] = 9;
    compiled.witness.complete(&mut words);
    let verifier = rcs::Verifier::new(&p, DOMAIN).unwrap();
    let mut execution = Execution::new(&rcs::prover::CompiledProgram::new(&p, DOMAIN));
    execution.final_times = vec![2];
    execution.spawn(0, DenseWitness::new(words));
    let proof = rcs::prover::prove(&p, &s, &mut execution).unwrap();
    verifier.verify(&s, &proof).unwrap();
    let mut wrong = s.clone();
    wrong.final_ram[0][0] = 8;
    assert!(verifier.verify(&wrong, &proof).is_err());
}

#[test]
fn isolated_ram_cycle_balances_the_multiset_but_fails_strict_time() {
    let mut builder = ComponentBuilder::new(0, 2);
    let address = builder.allocate_bits(32);
    let previous = builder.allocate_bits(32);
    let value = builder.allocate_word();
    let end = builder.ram_read(Word(0).low32(), previous, address, &[value]);
    for i in 0..32 {
        builder.assert_zero(end.bit(i).xor(Word(1).low32().bit(i)));
    }
    let compiled = builder.finish();
    let p = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![compiled.component],
    };
    let s = Statement {
        counts: vec![1],
        public_input: vec![0, 1],
        initial_ram: vec![vec![7]],
        final_ram: vec![vec![7]],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let verifier = rcs::Verifier::new(&p, DOMAIN).unwrap();
    let mut execution = Execution::new(&rcs::prover::CompiledProgram::new(&p, DOMAIN));
    execution.final_times = vec![0];
    let mut words = compiled.witness.allocate(&s.public_input);
    address.write(&mut words, 0);
    previous.write(&mut words, 1);
    words[value.0 as usize] = 7;
    compiled.witness.complete(&mut words);
    execution.spawn(0, DenseWitness::new(words));
    let proof = rcs::prover::prove(&p, &s, &mut execution).unwrap();
    assert!(matches!(
        verifier.verify(&s, &proof),
        Err(rcs::Error::Reduction("RMFE projection"))
    ));
}
