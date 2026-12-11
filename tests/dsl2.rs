use rcs::dsl::typed::{
    BuiltComponent, Compiler, Component, ComponentBuilder, Config, RcsBuilder, WitnessGenerator,
    WitnessProgram,
};
use rcs::E;

struct WithSubcircuit;

impl Component<64, Config> for WithSubcircuit {
    fn input_word_count(&self) -> usize {
        2
    }

    fn build<'scope>(&self, b: &mut impl ComponentBuilder<'scope, 64, Config>) {
        let [a, b_input] = b.input_words::<2>();
        let out = b.subcircuit::<2, 1>(&rcs::dsl::Subcircuit::word_and(), [&a, &b_input]);
        b.receive(&out);
    }
}

#[test]
fn typed_subcircuits_lower_and_emit_the_same_aligned_frame() {
    let mut builder = Compiler::default();
    builder.component("inline_and", &WithSubcircuit).unwrap();
    let program = builder.finish(0).unwrap();
    let execution = program
        .generator(0, |_, _, _, _| unreachable!())
        .generate(&[0x1234, 0xabcd])
        .unwrap();
    assert_eq!(execution.outputs, [0x1234 & 0xabcd]);
    assert_eq!(execution.frames[0][0].len(), 8);
    let mut generated = Vec::new();
    program.emit_rust(&mut generated).unwrap();
    assert!(String::from_utf8(generated).unwrap().contains("r[6]"));
}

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
    let graph = program.witness_graph(0).unwrap();
    assert!(matches!(
        graph.steps[0].output,
        rcs::dsl::WitnessOutput::Call { arguments: 2, .. }
    ));
    assert_eq!(graph.steps[0].preimage, [graph.inputs[0].id]);
    assert_eq!(graph.steps[1].preimage, [graph.inputs[1].id]);
    assert_eq!(graph.groups.len(), 1);
    assert!(graph.groups[0].completes_frame());
    assert_eq!(graph.groups[0].preimage, [graph.inputs[0].id]);
    assert!(graph.groups[0]
        .images
        .contains(&rcs::dsl::WitnessImage::ReturnedWord(1)));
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

use zoltraak_witness::{NativeError, NativeHost};

#[path = "fixtures/dsl2_static_witness.rs"]
mod dsl2_static_witness;

rcs::witness_advice! {
    fn low_bit(input: [u64; 1]) -> [u64; 1] {
        [input[0] & 1]
    }
}

struct Mask;

impl Component<64, Config> for Mask {
    fn input_word_count(&self) -> usize {
        1
    }

    fn build<'scope>(&self, b: &mut impl ComponentBuilder<'scope, 64, Config>) {
        let [input] = b.input_words::<1>();
        let [result] = b.static_advice(low_bit, [&input]);
        let [mask] = b.constant_words([1]);
        let [expected] = b.and_words([&input], [&mask]);
        let outputs = [result];
        b.assert_words_equal(&outputs, &[expected]);
        b.receive(&outputs);
    }
}


#[derive(Default)]
struct Host(Vec<Vec<u64>>);

impl NativeHost for Host {
    type Error = NativeError;

    fn advice(
        &mut self,
        _: u32,
        _: &'static str,
        _: &[u64],
        _: &mut [u64],
    ) -> std::result::Result<(), Self::Error> {
        panic!("static advice must not call the host")
    }

    fn external(
        &mut self,
        _: u32,
        _: u32,
        _: &[u64],
        _: &mut [u64],
    ) -> std::result::Result<(), Self::Error> {
        panic!("unexpected external call")
    }

    fn push_frame(&mut self, id: u32, frame: Vec<u64>) {
        assert_eq!(id, 0);
        self.0.push(frame);
    }
}

#[test]
fn emits_and_runs_static_advice_without_host_dispatch() {
    let mut compiler = Compiler::default();
    compiler.component("mask", &Mask).unwrap();
    let program = compiler.finish(0).unwrap();
    let source = program.rust_witness(0..1).unwrap();
    assert!(source.contains("// Component 0 defined at tests/dsl2.rs:"));
    let normalize = |source: &str| {
        source
            .lines()
            .filter(|line| !line.starts_with("// Component "))
            .flat_map(str::chars)
            .filter(|c| !c.is_whitespace())
            .collect::<String>()
    };
    assert_eq!(
        normalize(&source),
        normalize(include_str!("fixtures/dsl2_static_witness.rs")),
    );

    let mut host = Host::default();
    let graph = program.witness_graph(0).unwrap();
    let mut scheduler = rcs::dsl::scheduler::Scheduler::default();
    let mut argument = scheduler.hint();
    for group in graph.groups.iter().filter(|group| group.completes_frame()) {
        assert_eq!(group.preimage, [graph.inputs[0].id]);
        scheduler.schedule(&[argument.dependency()], vec![group]).unwrap();
    }
    assert!(scheduler.pop_ready().is_none());
    scheduler.publish(&mut argument, [13]).unwrap();
    assert!(scheduler.pop_ready().unwrap().completes_frame());
    assert_eq!(
        dsl2_static_witness::witness_mask(&mut host, *argument.value().unwrap()).unwrap(),
        [1],
    );
    assert!(scheduler.pop_ready().is_none());
    assert_eq!(host.0, [vec![13, 1]]);
}

#[test]
fn independent_calls_share_an_output_group_and_keep_distinct_reply_ports() {
    use rcs::dsl::{InputKind, WitnessImage, WitnessOutput};

    struct ParallelRoot;

    impl Component<64, Config> for ParallelRoot {
        fn input_word_count(&self) -> usize {
            2
        }

        fn build<'scope>(&self, b: &mut impl ComponentBuilder<'scope, 64, Config>) {
            let input = b.input_words::<2>();
            let [target] = b.constant_words([1]);
            let first = b.call::<2>(&target, &input);
            let second = b.call::<2>(&target, &input);
            b.receive(&[first[0], second[1]]);
        }
    }

    let mut compiler = Compiler::default();
    compiler.component("root", &ParallelRoot).unwrap();
    compiler.component("child", &Child).unwrap();
    let program = compiler.finish(0).unwrap();
    let graph = program.witness_graph(0).unwrap();
    let arguments = graph.inputs[0].id;
    let [first, second] = [graph.inputs[1].id, graph.inputs[2].id];
    for (step, reply) in [first, second].into_iter().enumerate() {
        assert_eq!(graph.inputs[reply.0].kind, InputKind::Reply { step });
        assert_eq!(
            graph.steps[step].output,
            WitnessOutput::Call { target: Some(1), arguments: 2, reply }
        );
    }
    let preimage = |image| {
        graph.output_groups.iter().find(|group| group.images.contains(&image))
            .expect("output belongs to a group")
            .preimage.as_slice()
    };
    assert_eq!(preimage(WitnessImage::Request(0)), [arguments]);
    assert_eq!(preimage(WitnessImage::Request(1)), [arguments]);
    assert_eq!(preimage(WitnessImage::ReturnedWord(0)), [first]);
    assert_eq!(preimage(WitnessImage::ReturnedWord(1)), [second]);
    assert_eq!(preimage(WitnessImage::Frame), [arguments, first, second]);
}
