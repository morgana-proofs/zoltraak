#![cfg(all(feature = "prover", not(feature = "flock")))]

const DOMAIN: rcs::Digest = rcs::Digest([4; 32]);

use rcs::description::{AffineBit, Layer, WordSource};
use rcs::prover::{
    CompiledProgram, Execution,
    witness::{DenseWitness, Instance},
};
use rcs::{Component, Program, Statement};

fn component() -> Component {
    Component {
        relation: Default::default(),
        witness_words: 2,
        initial: vec![AffineBit::wire(0)],
        layers: vec![Layer {
            left: vec![AffineBit::default()],
            right: vec![AffineBit::default()],
            add: vec![AffineBit::default()],
        }],
        residual: vec![AffineBit::wire(0)],
        left: vec![],
        right: vec![],
    }
}

#[test]
fn arbitrary_left_and_right_bit_maps_bind_the_committed_words() {
    parallel::set_num_threads(1);
    let left = WordSource::Affine(
        (0..64)
            .map(|b| AffineBit {
                constant: b % 7 == 0,
                terms: vec![(b + 63) % 128, (b + 71) % 128],
            })
            .collect(),
    );
    let right = WordSource::Affine(
        (0..64)
            .map(|b| AffineBit {
                constant: b % 3 == 0,
                terms: vec![(b + 59) % 128],
            })
            .collect(),
    );
    let words = vec![0xfedc_ba98_7654_3210, 0x1234_5678_9abc_def0];
    let output = left.evaluate(&words);
    let mut child_words = vec![0u64; 2];
    for bit in 0..64 {
        let column = (bit + 59) % 128;
        let value = (output >> bit & 1 != 0) ^ (bit % 3 == 0);
        child_words[column / 64] |= u64::from(value) << (column % 64);
    }
    assert_eq!(right.evaluate(&child_words), output);
    for count in [3u32, 17] {
        let mut entry = component();
        entry.right = vec![vec![WordSource::Constant(0), WordSource::Constant(0)]];
        entry.left = vec![
            vec![
                WordSource::Constant(0),
                WordSource::Constant(1),
                left.clone()
            ];
            count as usize
        ];
        let mut child = component();
        child.right = vec![vec![
            WordSource::Constant(0),
            WordSource::Constant(1),
            right.clone(),
        ]];
        let program = Program {
            version: rcs::PROTOCOL_VERSION,
            entry: 0,
            components: vec![entry, child],
        };
        let restored = Program::from_json(&program.to_json().unwrap()).unwrap();
        let verifier = rcs::Verifier::new(&restored, DOMAIN).unwrap();
        assert_eq!(restored.digest().unwrap(), program.digest().unwrap());
        let statement = Statement {
            counts: vec![1, count],
            public_input: vec![],
            initial_ram: vec![],
            final_ram: vec![],
            read_once: vec![],
            log_inv_rate: 1,
        };
        let mut execution = Execution::new(&CompiledProgram::new(&program, DOMAIN));
        execution.spawn(0, DenseWitness::new(words.clone()));
        execution.spawn_batch(1, count as usize, |_| {
            DenseWitness::new(child_words.clone())
        });
        let proof = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
        verifier.verify(&statement, &proof).unwrap();

        // This selected bit lives in the second input word, beyond the first word boundary.
        execution
            .witness_mut::<DenseWitness>(Instance {
                component: 1,
                index: count as usize - 1,
            })
            .words_mut()[1]
            .0 ^= 1 << 7;
        let invalid = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
        assert!(verifier.verify(&statement, &invalid).is_err());
        let mut wrong_id = program.clone();
        wrong_id.components[0].left[0][1] = WordSource::Constant(u64::MAX);
        let invalid = rcs::prover::prove(&wrong_id, &statement, &mut execution).unwrap();
        assert!(
            rcs::Verifier::new(&wrong_id, DOMAIN)
                .unwrap()
                .verify(&statement, &invalid)
                .is_err()
        );

        let mut old = program.clone();
        old.version = 4;
        assert!(old.validate().is_err());
        assert!(rcs::Verifier::new(&old, DOMAIN).is_err());
        let mut bad = program.clone();
        bad.components[0].left[0][2] = WordSource::Affine(vec![AffineBit::wire(128)]);
        assert!(bad.validate().is_err());
        bad.components[0].left[0][2] = WordSource::Affine(vec![AffineBit::default(); 65]);
        assert!(bad.validate().is_err());
    }
}
