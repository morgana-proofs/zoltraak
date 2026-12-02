#![cfg(all(feature = "prover", not(feature = "flock")))]

use rcs::description::{AffineBit, Layer, WordSource};
use rcs::prover::gkr::{QuadraticLayerProver, witness::PackedInputs};
use rcs::prover::witness::{
    ComponentProver, ComponentWitness, DenseWitness, GenericComponentProver, Instance,
};
use rcs::prover::{CompiledProgram, Execution};
use rcs::transcript::{ONE, ProofTranscript};
use rcs::{Component, Digest, Program, Statement};
use std::{cell::RefCell, rc::Rc, sync::Arc};

const DOMAIN: Digest = Digest([7; 32]);
const WIDTH: usize = 5;

struct NativeOnly {
    inner: GenericComponentProver,
    depth: usize,
    calls: Rc<RefCell<Vec<usize>>>,
}

impl ComponentProver for NativeOnly {
    fn prepare(
        &mut self,
        instances: &mut [Box<dyn ComponentWitness>],
        component: &Component,
        layout: &rcs::description::Layout,
    ) {
        self.inner.prepare(instances, component, layout);
    }
    fn layer(&mut self, index: usize) -> Box<dyn QuadraticLayerProver> {
        assert!(
            index < self.depth,
            "requested a non-existent component layer"
        );
        self.calls.borrow_mut().push(index);
        self.inner.layer(index)
    }
    fn inputs(&self) -> Arc<dyn PackedInputs> {
        self.inner.inputs()
    }
    fn invalidate(&mut self) {
        self.inner.invalidate();
    }
}

fn component(depth: usize) -> Component {
    Component {
        relation: Default::default(),
        witness_words: 2,
        initial: (0..WIDTH as u32).map(AffineBit::wire).collect(),
        layers: (0..depth)
            .map(|layer| Layer {
                left: (0..WIDTH as u32).map(AffineBit::wire).collect(),
                right: (0..WIDTH)
                    .map(|j| AffineBit::wire(((j + 1) % WIDTH) as u32))
                    .collect(),
                add: (0..WIDTH)
                    .map(|j| AffineBit {
                        constant: (j + layer) % 3 == 0,
                        terms: vec![((j + 2) % WIDTH) as u32],
                    })
                    .collect(),
            })
            .collect(),
        // Each component ends in a non-zero output, constrained against its
        // committed second word, with an additional affine constant.
        residual: (0..WIDTH)
            .map(|j| AffineBit {
                constant: j % 2 == 0,
                terms: vec![j as u32, (WIDTH + 64 + j) as u32],
            })
            .collect(),
        left: vec![],
        right: vec![],
    }
}

fn words(depth: usize, input: u64) -> Vec<u64> {
    let mut state = std::array::from_fn::<_, WIDTH, _>(|j| input >> j & 1 != 0);
    for layer in 0..depth {
        state = std::array::from_fn(|j| {
            (state[j] & state[(j + 1) % WIDTH]) ^ state[(j + 2) % WIDTH] ^ ((j + layer) % 3 == 0)
        });
    }
    let expected = state
        .iter()
        .enumerate()
        .fold(0, |out, (j, &b)| out | (u64::from(b ^ (j % 2 == 0)) << j));
    vec![input, expected]
}

#[test]
fn native_outputs_at_distinct_heights_bind_all_boundaries_and_only_request_real_layers() {
    parallel::set_num_threads(1);
    let depths = [4, 1, 2, 6];
    let counts = [1, 3, 17, 0];
    let mut program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: depths.into_iter().map(component).collect(),
    };
    program.components[0].right = vec![vec![WordSource::Constant(0); 2]];
    let statement = Statement {
        counts: counts.to_vec(),
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let verifier = rcs::Verifier::new(&program, DOMAIN).unwrap();
    let layout = verifier.layout(&statement).unwrap();
    assert_eq!(
        layout.depth, 4,
        "an empty deep component must not extend GKR"
    );
    let compiled = CompiledProgram::new(&program, DOMAIN);
    let mut execution = Execution::new(&compiled);
    let calls = depths.map(|_| Rc::new(RefCell::new(Vec::new())));
    for c in 0..depths.len() {
        for i in 0..counts[c] {
            execution.spawn(
                c,
                DenseWitness::new(words(
                    depths[c],
                    (i as u64 + 3).wrapping_mul(0x9e3779b97f4a7c15),
                )),
            );
        }
        execution.set_prover(
            c,
            NativeOnly {
                inner: GenericComponentProver::new(compiled.component(c)),
                depth: depths[c],
                calls: calls[c].clone(),
            },
        );
    }
    let proof = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &proof).unwrap();
    for c in 0..depths.len() {
        let expected = if counts[c] == 0 {
            vec![]
        } else {
            (0..depths[c]).rev().collect()
        };
        assert_eq!(*calls[c].borrow(), expected);
    }

    // Read the actual GKR claims from the fully verified transcript prefix.
    // Public tuple transposition consumes no transcript data.
    let mut reader = ProofTranscript::new(&proof, DOMAIN, statement.digest().unwrap(), true);
    rcs::verifier::pcs::read_commitment(&mut reader, layout.stack_log).unwrap();
    let boundary = rcs::verifier::product::read_boundary(&mut reader, &statement).unwrap();
    rcs::verifier::product::verify(&mut reader, &program, &statement, &layout, &boundary).unwrap();
    let _lambda = reader.sample();
    let prepared = rcs::verifier::coefficients::PreparedBoundaryMaps::new(&program);
    let claims =
        rcs::verifier::gkr::reduce(&mut reader, &program, &statement, &layout, &prepared).unwrap();
    assert_eq!(claims.len(), 4); // input plus three native output boundaries
    for (claim, &component) in claims[1..].iter().zip(&[0, 2, 1]) {
        for c in 0..program.components.len() {
            assert_eq!(claim.has_component(c), c == component);
        }
        let positions = proof
            .stream
            .iter()
            .enumerate()
            .filter_map(|(i, &v)| (v == claim.value).then_some(i))
            .collect::<Vec<_>>();
        assert_eq!(
            positions.len(),
            1,
            "boundary scalar is uniquely identifiable"
        );
        let mut forged = proof.clone();
        forged.stream[positions[0]] += ONE;
        assert!(verifier.verify(&statement, &forged).is_err());
    }

    // Each native height must still reject an invalid output, including the
    // shortest component below every other live component's GKR layers.
    for c in 0..3 {
        let id = Instance {
            component: c,
            index: counts[c] as usize - 1,
        };
        execution.witness_mut::<DenseWitness>(id).words_mut()[1].0 ^= 1;
        let invalid = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
        assert!(
            verifier.verify(&statement, &invalid).is_err(),
            "component {c}, height {}",
            depths[c]
        );
        execution.witness_mut::<DenseWitness>(id).words_mut()[1].0 ^= 1;
    }
}
