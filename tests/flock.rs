#![cfg(all(feature = "flock", feature = "prover"))]

use rcs::compiler::{ComponentBuilder, Word};
use rcs::description::AffineBit;
use rcs::prover::{CompiledProgram, Execution, witness::DenseWitness};
use rcs::{Program, Statement};

#[test]
fn flock_binds_ports_without_local_checks() {
    let mut entry = ComponentBuilder::new(0, 3);
    let args = [Word(0), Word(1), Word(2)];
    for _ in 0..3 {
        entry.call(1, &args);
    }
    let mut entry = entry.finish().component;
    entry.residual[0] = AffineBit::default();
    let mut child = ComponentBuilder::new(1, 3).finish().component;
    child.residual[0] = AffineBit::default();
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![entry, child],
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
        let mut execution = Execution::new(&CompiledProgram::new(program, program.digest().unwrap()));
        execution.spawn(0, DenseWitness::new(statement.public_input.clone()));
        for _ in 0..3 {
            execution.spawn(1, DenseWitness::new(statement.public_input.clone()));
        }
        execution
    };

    let mut execution = execution_for(&program);
    let proof = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    rcs::Verifier::new(&program, program.digest().unwrap()).unwrap().verify(&statement, &proof).unwrap();

    let mut changed = statement.clone();
    changed.public_input[2] ^= 1;
    assert!(rcs::Verifier::new(&program, program.digest().unwrap()).unwrap().verify(&changed, &proof).is_err());
}
