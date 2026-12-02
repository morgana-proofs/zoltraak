#![cfg(all(feature = "prover", not(feature = "flock")))]

use rcs::description::{AffineBit, Layer, WordSource};
use rcs::prover::{
    CompiledProgram, Execution,
    witness::{DenseWitness, Instance},
};
use rcs::{Component, Digest, Program, Statement};

fn component(id: u64, initial: usize, widths: &[usize]) -> Component {
    let input = vec![WordSource::Constant(0), WordSource::Constant(id)];
    Component {
        relation: Default::default(),
        witness_words: 1,
        initial: vec![AffineBit::wire(0); initial],
        layers: widths
            .iter()
            .map(|&w| Layer {
                left: vec![AffineBit::wire(0); w],
                right: vec![AffineBit::constant(true); w],
                add: vec![AffineBit::default(); w],
            })
            .collect(),
        residual: vec![AffineBit::wire(0)],
        left: if id == 0 { vec![] } else { vec![input.clone()] },
        right: vec![input],
    }
}

fn gkr_scalars(
    program: &Program,
    statement: &Statement,
    layout: &rcs::description::Layout,
    domain: Digest,
    proof: &rcs::Proof,
) -> usize {
    let mut reader =
        rcs::transcript::ProofTranscript::new(proof, domain, statement.digest().unwrap(), true);
    rcs::verifier::pcs::read_commitment(&mut reader, layout.stack_log).unwrap();
    let boundary = rcs::verifier::product::read_boundary(&mut reader, statement).unwrap();
    rcs::verifier::product::verify(&mut reader, program, statement, layout, &boundary).unwrap();
    reader.sample();
    let start = reader.stream_offset();
    let prepared = rcs::verifier::coefficients::PreparedBoundaryMaps::new(program);
    rcs::verifier::gkr::reduce(&mut reader, program, statement, layout, &prepared).unwrap();
    reader.stream_offset() - start
}

#[test]
fn changing_wire_widths_and_growing_instance_axes_keep_semantic_component_ids() {
    parallel::set_num_threads(1);
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![
            component(0, 129, &[3]),
            component(1, 17, &[1]),
            component(2, 5, &[65, 3, 129, 1]),
            component(3, 13, &[1025; 6]),
        ],
    };
    let statement = Statement {
        counts: vec![1, 100, 1, 0],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let domain = Digest([83; 32]);
    let verifier = rcs::Verifier::new(&program, domain).unwrap();
    let layout = verifier.layout(&statement).unwrap();
    assert_eq!((layout.x, layout.y, layout.z, layout.depth), (6, 7, 2, 4));
    let shapes = layout
        .gkr
        .layers
        .iter()
        .map(|s| (s.x, s.y, s.z, s.components.clone()))
        .collect::<Vec<_>>();
    assert_eq!(
        shapes,
        vec![
            (7, 7, 2, vec![2, 0, 1]),
            (2, 0, 0, vec![2]),
            (8, 0, 0, vec![2]),
            (0, 0, 0, vec![2])
        ]
    );
    assert_eq!(
        layout.gkr.outputs[1].as_ref().unwrap().components,
        vec![0, 1]
    );
    assert_eq!(
        layout.gkr.layers[0].scatter(&[11, 13, 17, 19], 4),
        vec![13, 17, 11, 0]
    );
    let compiled = CompiledProgram::new(&program, domain);
    let mut execution = Execution::new(&compiled);
    for (c, &count) in statement.counts.iter().enumerate() {
        for i in 0..count {
            execution.spawn(c, DenseWitness::new(vec![2 * (u64::from(i) + 1)]));
        }
    }
    let proof = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &proof).unwrap();
    assert_eq!(layout.gkr.sumcheck_rounds(), 22);
    // Four47-scalar products, four projection nonces and twelve terminal
    // scalars; nineteen cubic local rounds and three quadratic pack rounds.
    assert_eq!(
        gkr_scalars(&program, &statement, &layout, domain, &proof),
        4 * (47 + 1 + 3) + 19 * 3 + 3 * 2
    );
    for c in [0, 1, 2] {
        let id = Instance {
            component: c,
            index: statement.counts[c] as usize - 1,
        };
        execution.witness_mut::<DenseWitness>(id).words_mut()[0].0 ^= 1;
        let bad = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
        assert!(verifier.verify(&statement, &bad).is_err(), "component {c}");
        execution.witness_mut::<DenseWitness>(id).words_mut()[0].0 ^= 1;
    }
}

#[test]
fn one_instance_one_wire_has_no_seed_or_local_or_pack_rounds() {
    parallel::set_num_threads(1);
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![component(0, 1, &[1])],
    };
    let statement = Statement {
        counts: vec![1],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let domain = Digest([84; 32]);
    let verifier = rcs::Verifier::new(&program, domain).unwrap();
    let layout = verifier.layout(&statement).unwrap();
    assert_eq!((layout.x, layout.y, layout.z), (6, 0, 0));
    assert_eq!(layout.gkr.sumcheck_rounds(), 0);
    let s = &layout.gkr.layers[0];
    assert_eq!((s.x, s.y, s.z), (0, 0, 0));
    let output = layout.gkr.outputs[1].as_ref().unwrap();
    assert_eq!((output.x, output.z), (0, 0));
    let compiled = CompiledProgram::new(&program, domain);
    let mut execution = Execution::new(&compiled);
    execution.spawn(0, DenseWitness::new(vec![0]));
    let proof = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &proof).unwrap();
    assert_eq!(
        gkr_scalars(&program, &statement, &layout, domain, &proof),
        47 + 1 + 3
    );
    execution
        .witness_mut::<DenseWitness>(Instance {
            component: 0,
            index: 0,
        })
        .words_mut()[0]
        .0 = 1;
    let bad = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    assert!(verifier.verify(&statement, &bad).is_err());
}
