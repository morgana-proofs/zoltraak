#![cfg(feature = "prover")]

use rcs::compiler::{ComponentBuilder, Word};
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
    let key = verifier(&p);
    let mut frames = vec![vec![], vec![]];
    let mut args = entry.witness.allocate(&[]);
    entry.witness.complete(&mut args);
    frames[0].push(args);
    for (i, v) in [7, 11, 13].into_iter().enumerate() {
        let mut words = reader.witness.allocate(&[]);
        words[address.0 as usize] = i as u64;
        words[value.0 as usize] = v;
        reader.witness.complete(&mut words);
        frames[1].push(words);
    }
    let (h, w) = pack_frames(key.program(), &frames, vec![]).unwrap();
    let proof = key.prove(&s, &h, &w).unwrap();
    key.verify(&s, &h, &proof).unwrap();
    let mut missing = p.clone();
    missing.components[0].left[0][1] = rcs::description::WordSource::Constant(u64::MAX);
    let wrong_key = verifier(&missing);
    let invalid = wrong_key.prove(&s, &h, &w).unwrap();
    assert!(wrong_key.verify(&s, &h, &invalid).is_err());
    frames[1][1][address.0 as usize] = 0;
    frames[1][1][value.0 as usize] = 7;
    let (h, w) = pack_frames(key.program(), &frames, vec![]).unwrap();
    let duplicate = key.prove(&s, &h, &w).unwrap();
    assert!(key.verify(&s, &h, &duplicate).is_err());
    let mut changed = s.clone();
    changed.read_once[0][0] ^= 1;
    assert!(key.verify(&changed, &h, &proof).is_err());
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
    let key = verifier(&p);
    let (h, w) = pack_frames(key.program(), &[vec![words]], vec![2]).unwrap();
    let proof = key.prove(&s, &h, &w).unwrap();
    key.verify(&s, &h, &proof).unwrap();
    let mut wrong = s.clone();
    wrong.final_ram[0][0] = 8;
    assert!(key.verify(&wrong, &h, &proof).is_err());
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
    let key = verifier(&p);
    let mut words = compiled.witness.allocate(&s.public_input);
    address.write(&mut words, 0);
    previous.write(&mut words, 1);
    words[value.0 as usize] = 7;
    compiled.witness.complete(&mut words);
    let (h, w) = pack_frames(key.program(), &[vec![words]], vec![0]).unwrap();
    let proof = key.prove(&s, &h, &w).unwrap();
    assert!(key.verify(&s, &h, &proof).is_err());
}
