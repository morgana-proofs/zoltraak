#![cfg(feature = "prover")]
//! The Reed-Solomon Boolean profile against the ordinary one.
#[path = "../examples/support/boolean.rs"]
mod boolean;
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

struct Case {
    program: Program,
    statement: Statement,
    frames: Vec<Vec<Vec<u64>>>,
}

/// Two mixers of different depth share the read-once cells.
fn case(counts: [usize; 2]) -> Case {
    let rounds = [3, 5];
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![
            boolean::entry(),
            boolean::mixer(rounds[0], false, true),
            boolean::mixer(rounds[1], false, true),
        ],
    };
    let cell = |i: usize| (i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let mut frames = vec![vec![vec![0]]];
    let mut next = 0;
    for (rounds, n) in rounds.into_iter().zip(counts) {
        frames.push(
            (next..next + n)
                .map(|i| boolean::frame(rounds, i, cell(i), true))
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
fn broken_gates_at_small_sizes_are_rejected() {
    // Fewer than seven pack coordinates, down to a single pack.
    for counts in [[1, 1], [3, 64], [65, 200], [1000, 513]] {
        let case = case(counts);
        let key = key(&case.program, BooleanBackend::Rs64).unwrap();
        for component in [1, 2] {
            let mut frames = case.frames.clone();
            let last = frames[component].len() - 1;
            frames[component][last][2] ^= 1 << 11;
            assert!(!accepts(&key, &case, &frames), "{counts:?} {component}");
        }
    }
}

#[test]
fn errors_under_equal_fixed_weights_are_rejected() {
    let case = case([8200, 9000]);
    let key = key(&case.program, BooleanBackend::Rs64).unwrap();
    // 128 packs apart, in two rows of one instance, and in two components.
    for errors in [
        [(1, 0, 2, 3), (1, 8192, 2, 3)],
        [(1, 77, 2, 5), (1, 77, 3, 5)],
        [(1, 500, 2, 9), (2, 500, 2, 9)],
    ] {
        let mut frames = case.frames.clone();
        for (component, instance, word, bit) in errors {
            frames[component][instance][word] ^= 1 << bit;
        }
        assert!(!accepts(&key, &case, &frames), "{errors:?}");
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
    for backend in [BooleanBackend::Ordinary, BooleanBackend::Rmfe16] {
        let other = self::key(&case.program, backend).unwrap();
        assert_ne!(key.program_id(), other.program_id());
        assert!(other.verify(&case.statement, &header, &proof).is_err());
    }
}

#[test]
fn keccak_packs_join_rs64_at_the_first_shared_instance_bit() {
    use rcs::description::WordSource::{Constant, Witness};

    // The first mixer sends its public value through Keccak. The second
    // keeps the common instance axis wider than the Keccak one in some cases.
    // Cover zero, one and two private pack bits, then shared pack bits.
    for n in [1, 16, 17, 32, 33, 63, 64, 65, 257] {
        let mut case = case([n, 129]);
        let caller = &mut case.program.components[1];
        let start = caller.witness_words;
        caller.witness_words += 25;
        let mut call = vec![Constant(0), Constant(3), Witness(1)];
        call.extend(vec![Constant(0); 24]);
        call.extend((start..start + 25).map(Witness));
        caller.left.push(call);
        case.program
            .components
            .push(rcs::programs::keccak::callable_permutation(3));
        case.statement.counts.push(n as u32);
        let mut permutations = Vec::with_capacity(n);
        for frame in &mut case.frames[1] {
            let mut input = [0u64; 25];
            input[0] = frame[1];
            let mut output = input;
            keccak256::keccak_f(&mut output);
            frame.extend(output);
            permutations.push([output, input].concat());
        }
        case.frames.push(permutations);

        let key = key(&case.program, BooleanBackend::Rs64).unwrap();
        let (header, mut words) = pack_frames(key.program(), &case.frames, vec![]).unwrap();
        let proof = key.prove(&case.statement, &header, &words).unwrap();
        key.verify(&case.statement, &header, &proof).unwrap();
        // Corrupt a midpoint in the last block. For odd counts this is
        // the singleton tail. Both ends and the call bus still agree.
        let last_bits = n.trailing_zeros() as u8;
        let tail = header
            .tiles
            .iter()
            .find(|t| t.component == 3 && t.instance_bits == last_bits && t.local.offset == 0)
            .unwrap();
        words[tail.source_offset as usize / 64] ^= 1;
        let bad = key.prove(&case.statement, &header, &words).unwrap();
        assert!(key.verify(&case.statement, &header, &bad).is_err(), "n={n}");
    }
}
