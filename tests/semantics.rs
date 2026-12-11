#![cfg(feature = "prover")]

use rcs::dsl::{self, Builder, Word};
use rcs::verifier::{Profile, pack_frames};
use rcs::{Program, Statement};

fn verifier(p: &Program) -> rcs::Verifier {
    rcs::Verifier::new(rcs::verifier::Program::from_rcs(p, Profile::default()).unwrap()).unwrap()
}

#[test]
fn native_word_only_proof_checks_extension_coefficients_with_matching_memory() {
    use rcs::description::WordSource::{Constant as C, Witness as W};
    use rcs::description::{FieldAffine, Relation};
    let u = [0, 1];
    let u2 = rcs::E::new(0, 1).square();
    // u(x+1) * uy = u²z. Changing z keeps the memory tuples balanced.
    let row = [
        FieldAffine {
            constant: u,
            terms: vec![(0, u)],
        },
        FieldAffine {
            constant: [0; 2],
            terms: vec![(1, u)],
        },
        FieldAffine {
            constant: [0; 2],
            terms: vec![(2, [u2.c0, u2.c1])],
        },
    ];
    let component = rcs::Component {
        subcircuits: vec![],
        witness_words: 3,
        relation: Relation::FieldR1cs { rows: vec![row] },
        left: vec![vec![C(1), C(1 << 32), W(2)]],
        right: vec![
            vec![C(0), C(0)],
            vec![C(1), C(0), W(0)],
            vec![C(2), C(0), W(1)],
        ],
    };
    let key = verifier(&Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![component],
    });
    let x = rcs::K(0x977a_91b7_771b_0011);
    let y = rcs::K(0xb477_6e52_0000_0091);
    for bad in [false, true] {
        let z = ((x + rcs::K(1)) * y).0 ^ u64::from(bad);
        let statement = Statement {
            counts: vec![1],
            public_input: vec![],
            initial_ram: vec![vec![x.0]],
            final_ram: vec![vec![z]],
            read_once: vec![vec![y.0]],
            log_inv_rate: 1,
        };
        let (header, words) =
            pack_frames(key.program(), &[vec![vec![x.0, y.0, z]]], vec![1]).unwrap();
        assert!(
            header
                .tiles
                .iter()
                .all(|t| t.view == rcs::verifier::View::Word)
        );
        let proof = key.prove(&statement, &header, &words).unwrap();
        assert_eq!(key.verify(&statement, &header, &proof).is_ok(), !bad);
    }
}

#[test]
fn read_once_inputs_non_power_of_two_counts_and_unknown_call_ids() {
    let mut entry = Builder::new(0);
    for _ in 0..3 {
        entry.call(Word::constant(1), &[], 0);
    }
    let mut reader = Builder::new(0);
    let row = reader.advice("public row", &[], 2);
    reader.receive(2, &row);
    let program = dsl::Program::compile(0, vec![entry.finish(&[]), reader.finish(&[])]).unwrap();
    let s = Statement {
        counts: vec![1, 3],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![vec![7], vec![11], vec![13]],
        log_inv_rate: 1,
    };
    let run = |addresses: [usize; 3]| {
        let mut addresses = addresses.into_iter();
        program.run(0, &[], |_, site, _, _| {
            assert_eq!(site, "public row");
            let address = addresses.next().unwrap();
            Ok(vec![address as u64, s.read_once[address][0]])
        }).unwrap().frames
    };

    let key = verifier(&program.source);
    let (h, w) = pack_frames(key.program(), &run([0, 1, 2]), vec![]).unwrap();
    let proof = key.prove(&s, &h, &w).unwrap();
    key.verify(&s, &h, &proof).unwrap();

    let mut missing = program.source.clone();
    missing.components[0].left[0][1] = rcs::description::WordSource::Constant(u64::MAX);
    let wrong_key = verifier(&missing);
    let invalid = wrong_key.prove(&s, &h, &w).unwrap();
    assert!(wrong_key.verify(&s, &h, &invalid).is_err());

    let (duplicate_header, duplicate_words) =
        pack_frames(key.program(), &run([0, 0, 2]), vec![]).unwrap();
    let duplicate = key.prove(&s, &duplicate_header, &duplicate_words).unwrap();
    assert!(key.verify(&s, &duplicate_header, &duplicate).is_err());
    let mut changed = s.clone();
    changed.read_once[0][0] ^= 1;
    assert!(key.verify(&changed, &h, &proof).is_err());
}

// A RAM state tuple is [1, address | (timestamp << 32), value].
fn ram_state(b: &mut Builder, address: Word, time: Word) -> Word {
    b.assert_unsigned(address, 32);
    b.assert_unsigned(time, 32);
    let high = b.rotate_left(time, 32);
    b.xor(address, high)
}

fn ram_transition(
    b: &mut Builder,
    address: Word,
    previous: Word,
    time: Word,
    read: Word,
    write: Word,
) {
    let before = ram_state(b, address, previous);
    let after = ram_state(b, address, time);
    b.receive(1, &[before, read]);
    b.send(1, &[after, write]);
}

fn assert_strict_time(b: &mut Builder, previous: Word, time: Word, slack: Word) {
    let next = b.add32(previous, Word::constant(1));
    b.assert_add32(next, slack, time);
}

#[test]
fn spice_coupled_access_read_and_temporal_handoff() {
    let mut b = Builder::new(2);
    let [token, end] = [b.input(0), b.input(1)];
    let advice = b.advice("RAM access", &[], 5);
    let [address, previous, read, write, slack] = advice.try_into().unwrap();
    let t1 = b.add32(token, Word::constant(1));
    assert_strict_time(&mut b, previous, t1, slack);
    ram_transition(&mut b, address, previous, t1, read, write);
    let t2 = b.add32(t1, Word::constant(1));
    ram_transition(&mut b, address, t1, t2, write, write);
    let difference = b.xor(t2, end);
    b.assert_unsigned(difference, 0);
    let program = dsl::Program::compile(0, vec![b.finish(&[])]).unwrap();
    let s = Statement {
        counts: vec![1],
        public_input: vec![0, 2],
        initial_ram: vec![vec![7]],
        final_ram: vec![vec![9]],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let frames = program.run(0, &s.public_input, |_, site, _, _| {
        assert_eq!(site, "RAM access");
        Ok(vec![0, 0, 7, 9, 0])
    }).unwrap().frames;
    let key = verifier(&program.source);
    let (h, w) = pack_frames(key.program(), &frames, vec![2]).unwrap();
    let proof = key.prove(&s, &h, &w).unwrap();
    key.verify(&s, &h, &proof).unwrap();
    let mut wrong = s.clone();
    wrong.final_ram[0][0] = 8;
    assert!(key.verify(&wrong, &h, &proof).is_err());
}

#[test]
fn isolated_ram_cycle_balances_the_multiset_but_fails_strict_time() {
    let s = Statement {
        counts: vec![1],
        public_input: vec![0, 1],
        initial_ram: vec![vec![7]],
        final_ram: vec![vec![7]],
        read_once: vec![],
        log_inv_rate: 1,
    };
    for strict in [false, true] {
        let mut b = Builder::new(2);
        let [token, end] = [b.input(0), b.input(1)];
        let advice = b.advice("RAM read", &[], 4);
        let [address, previous, value, slack] = advice.try_into().unwrap();
        let time = b.add32(token, Word::constant(1));
        if strict {
            assert_strict_time(&mut b, previous, time, slack);
        }
        let difference = b.xor(time, end);
        b.assert_unsigned(difference, 0);
        ram_transition(&mut b, address, previous, time, value, value);
        let program = dsl::Program::compile(0, vec![b.finish(&[])]).unwrap();
        let frames = program.run(0, &s.public_input, |_, site, _, _| {
            assert_eq!(site, "RAM read");
            Ok(vec![0, 1, 7, 0])
        }).unwrap().frames;
        let key = verifier(&program.source);
        let (h, w) = pack_frames(key.program(), &frames, vec![0]).unwrap();
        let proof = key.prove(&s, &h, &w).unwrap();
        assert_eq!(key.verify(&s, &h, &proof).is_ok(), !strict);
    }
}
