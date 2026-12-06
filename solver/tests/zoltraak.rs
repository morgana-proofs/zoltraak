use morgana_lean_solver::{
    BuiltComponent, Component, ComponentBuilder, RcsBuilder, WitnessGenerator, WitnessProgram,
    zoltraak::{Compiler, Config},
};
use rcs::E;

struct Root;

impl Component<64, Config> for Root {
    fn input_word_count(&self) -> usize {
        2
    }

    fn build<'scope>(&self, b: &mut impl ComponentBuilder<'scope, 64, Config>) {
        let input = b.input_words::<2>();
        let [target] = b.constant_words([1]);
        let output = b.call::<2>(&target, &input);
        b.receive(&output);
    }
}

struct Child;

impl Component<64, Config> for Child {
    fn input_word_count(&self) -> usize {
        2
    }

    fn build<'scope>(&self, b: &mut impl ComponentBuilder<'scope, 64, Config>) {
        let [input] = b.input_fields::<1>();
        let [factor] = b.constant_fields([E::new(7, 5)]);
        let [result] = b.mul_fields([&input], [&factor]);
        let result = b.field2words(&result);

        let [advised] = b.advice_words::<1>("low bit", &result);
        let [[advised_bit, ..]] = b.word2bits([&advised]);
        let [[result_bit, ..]] = b.word2bits([&result[0]]);
        b.assert_bits_equal(&[advised_bit], &[result_bit]);
        b.receive(&result);
    }
}

#[test]
fn lowers_and_executes_a_mixed_component_call() {
    let mut builder = Compiler::default();
    assert_eq!(builder.component("root", &Root).unwrap(), 0);
    assert_eq!(builder.component("child", &Child).unwrap(), 1);
    let program = builder.finish(0).unwrap();
    let verifier = program
        .verifier(rcs::verifier::Profile {
            boolean: rcs::verifier::BooleanBackend::Rmfe16,
            ..Default::default()
        })
        .unwrap();
    let expected = E::new(23, 42) * E::new(7, 5);
    let run = program
        .generator(0, |owner, site, args, count| {
            assert_eq!((owner, site, count), (1, "low bit", 1));
            Ok(vec![args[0] & 1])
        })
        .generate(&[23, 42])
        .unwrap();
    assert_eq!(run.outputs, [expected.c0, expected.c1]);
    assert_eq!(run.frames.iter().map(Vec::len).collect::<Vec<_>>(), [1, 1]);

    #[cfg(feature = "prover")]
    {
        let statement = rcs::Statement {
            counts: vec![1, 1],
            public_input: vec![23, 42, expected.c0, expected.c1],
            initial_ram: vec![],
            final_ram: vec![],
            read_once: vec![],
            log_inv_rate: 1,
        };
        let (header, words) =
            rcs::verifier::pack_frames(verifier.program(), &run.frames, vec![]).unwrap();
        let proof = verifier.prove(&statement, &header, &words).unwrap();
        verifier.verify(&statement, &header, &proof).unwrap();
    }
    #[cfg(not(feature = "prover"))]
    assert_eq!(verifier.program().components.len(), 2);

    let evaluate_port = |side: &[rcs::description::Tuple], frame: &[u64]| {
        side[0].iter().map(|word| word.evaluate(frame)).collect::<Vec<_>>()
    };
    let root = program.component(0).unwrap();
    let child = program.component(1).unwrap();
    assert_eq!(
        evaluate_port(root.left_mat(), &run.frames[0][0]),
        evaluate_port(child.right_mat(), &run.frames[1][0]),
    );

    let mut emitted = Vec::new();
    root.witness_program().emit_rust(&mut emitted).unwrap();
    let emitted = String::from_utf8(emitted).unwrap();
    assert!(emitted.contains("witness_child(h,"));
    assert!(emitted.contains("h.advice(1, \"low bit\""));
}
