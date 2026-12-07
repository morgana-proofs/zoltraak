#![cfg(feature = "prover")]
//! The Reed-Solomon Boolean profile against the ordinary one.
use rcs::compiler::{CompiledComponent, ComponentBuilder, Word};
use rcs::verifier::{BooleanBackend, Profile, pack_frames};
use rcs::{Program, Statement, Verifier};

fn key(program: &Program, boolean: BooleanBackend) -> rcs::Result<Verifier> {
    Verifier::new(rcs::verifier::Program::from_rcs(
        program,
        Profile {
            boolean,
            ..Default::default()
        },
    )?)
}

/// `rounds` rounds of 64 AND gates on the value of one read-once cell.
fn mixer(id: u32, rounds: usize) -> (CompiledComponent, Word, Word) {
    let mut b = ComponentBuilder::new(id, 0);
    let address = b.allocate_word();
    let value = b.allocate_word();
    b.read_once(address, &[value]);
    let mut x: Vec<_> = (0..64).map(|i| value.bits().bit(i)).collect();
    for _ in 0..rounds {
        x = (0..64)
            .map(|i| {
                let other = x[(i + 7) % 64].clone().xor(x[(i + 13) % 64].clone());
                b.product(x[i].clone(), other).xor(x[(i + 1) % 64].clone())
            })
            .collect();
    }
    let mut compiled = b.finish();
    compiled.component.right.remove(0);
    (compiled, address, value)
}

struct Case {
    program: Program,
    statement: Statement,
    frames: Vec<Vec<Vec<u64>>>,
}

/// Two mixers of different depth share the read-once cells.
fn case(counts: [usize; 2]) -> Case {
    let entry = ComponentBuilder::new(0, 0).finish();
    let workers = [mixer(1, 3), mixer(2, 5)];
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![
            entry.component.clone(),
            workers[0].0.component.clone(),
            workers[1].0.component.clone(),
        ],
    };
    let cell = |i: usize| (i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let mut root = entry.witness.allocate(&[]);
    entry.witness.complete(&mut root);
    let mut frames = vec![vec![root]];
    let mut next = 0;
    for ((worker, address, value), n) in workers.iter().zip(counts) {
        frames.push(
            (next..next + n)
                .map(|i| {
                    let mut words = worker.witness.allocate(&[]);
                    words[address.0 as usize] = i as u64;
                    words[value.0 as usize] = cell(i);
                    worker.witness.complete(&mut words);
                    words
                })
                .collect(),
        );
        next += n;
    }
    Case {
        program,
        statement: Statement {
            counts: vec![1, counts[0] as u32, counts[1] as u32],
            public_input: vec![],
            initial_ram: vec![],
            final_ram: vec![],
            read_once: (0..next).map(|i| vec![cell(i)]).collect(),
            log_inv_rate: 1,
        },
        frames,
    }
}

fn accepts(key: &Verifier, case: &Case, frames: &[Vec<Vec<u64>>]) -> bool {
    let (header, words) = pack_frames(key.program(), frames, vec![]).unwrap();
    let proof = key.prove(&case.statement, &header, &words).unwrap();
    key.verify(&case.statement, &header, &proof).is_ok()
}

#[test]
fn valid_executions_at_ragged_sizes() {
    // One pack, a partial pack, several inner groups, and more than one block of 128 packs.
    for counts in [[1, 1], [3, 64], [65, 200], [1000, 513], [8200, 9000]] {
        let case = case(counts);
        for backend in [BooleanBackend::Ordinary, BooleanBackend::Rs64] {
            let key = key(&case.program, backend).unwrap();
            assert!(accepts(&key, &case, &case.frames), "{counts:?} {backend:?}");
        }
    }
}

#[test]
fn a_single_broken_gate_is_rejected() {
    let case = case([8200, 9000]);
    let key = key(&case.program, BooleanBackend::Rs64).unwrap();
    // (component, instance, frame word, bit): product bits start at word 2.
    for (component, instance, word, bit) in [
        (1, 0, 2, 0),
        (1, 63, 2, 63),
        (1, 64, 3, 17),
        (1, 8191, 4, 1),
        (1, 8199, 2, 5),
        (2, 511, 6, 40),
        (2, 8192, 2, 9),
        (2, 8999, 6, 63),
    ] {
        let mut frames = case.frames.clone();
        frames[component][instance][word] ^= 1 << bit;
        assert!(
            !accepts(&key, &case, &frames),
            "component {component} instance {instance} word {word} bit {bit}"
        );
    }
}

#[test]
fn compensating_errors_in_one_block_are_rejected() {
    // The fixed pack weights must not let two broken instances cancel.
    let case = case([8200, 9000]);
    let key = key(&case.program, BooleanBackend::Rs64).unwrap();
    for pair in [
        [(0, 0), (64, 0)],
        [(5, 3), (5 + 64 * 8, 3)],
        [(100, 7), (164, 7)],
    ] {
        let mut frames = case.frames.clone();
        for (instance, bit) in pair {
            frames[1][instance][2] ^= 1 << bit;
        }
        assert!(!accepts(&key, &case, &frames), "{pair:?}");
    }
}

#[test]
fn a_changed_public_cell_is_rejected() {
    let case = case([65, 200]);
    let key = key(&case.program, BooleanBackend::Rs64).unwrap();
    let (header, words) = pack_frames(key.program(), &case.frames, vec![]).unwrap();
    let proof = key.prove(&case.statement, &header, &words).unwrap();
    key.verify(&case.statement, &header, &proof).unwrap();
    let mut other = case.statement.clone();
    other.read_once[70][0] ^= 1;
    assert!(key.verify(&other, &header, &proof).is_err());
    // A proof made under one profile is not a proof under another.
    let ordinary = self::key(&case.program, BooleanBackend::Ordinary).unwrap();
    assert!(ordinary.verify(&case.statement, &header, &proof).is_err());
}

#[test]
fn keccak_programs_are_refused() {
    let entry = ComponentBuilder::new(0, 0).finish();
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![
            entry.component,
            rcs::programs::keccak::callable_permutation(1),
        ],
    };
    assert!(key(&program, BooleanBackend::Rs64).is_err());
    assert!(key(&program, BooleanBackend::Rmfe16).is_ok());
}
