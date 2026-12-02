#![cfg(all(feature = "prover", not(feature = "flock")))]

const DOMAIN: rcs::Digest = rcs::Digest([1; 32]);

use primitives::field::F128;
use rcs::description::{AffineBit, Layer, WordSource};
use rcs::prover::gkr::witness::PackedInputs;
use rcs::prover::gkr::{PowerField, QuadraticLayerProver, TailMessage};
use rcs::prover::witness::{ComponentProver, ComponentWitness, GenericComponentProver};
use rcs::prover::{Execution, witness::DenseWitness};
use rcs::{Component, Program, Statement};
use std::sync::Arc;
use std::{cell::Cell, rc::Rc};

struct OverrideProver {
    inner: GenericComponentProver,
    responses: Rc<Cell<usize>>,
    corrupt: bool,
}
struct OverrideLayer {
    inner: Box<dyn QuadraticLayerProver>,
    responses: Rc<Cell<usize>>,
    corrupt: bool,
}
impl ComponentProver for OverrideProver {
    fn prepare(
        &mut self,
        instances: &mut [Box<dyn ComponentWitness>],
        component: &Component,
        layout: &rcs::description::Layout,
    ) {
        self.inner.prepare(instances, component, layout);
    }
    fn layer(&mut self, index: usize) -> Box<dyn QuadraticLayerProver> {
        Box::new(OverrideLayer {
            inner: self.inner.layer(index),
            responses: self.responses.clone(),
            corrupt: self.corrupt,
        })
    }
    fn inputs(&self) -> Arc<dyn PackedInputs> {
        self.inner.inputs()
    }
    fn invalidate(&mut self) {
        self.inner.invalidate();
    }
}
impl QuadraticLayerProver for OverrideLayer {
    fn product(&mut self, weights: &[F128], point: &[F128]) -> [F128; 47] {
        self.inner.product(weights, point)
    }
    fn skip(&mut self, field: Arc<PowerField>, s: F128) -> Vec<F128> {
        self.inner.skip(field, s)
    }
    fn start_tail(&mut self, challenges: &[F128]) -> TailMessage {
        self.inner.start_tail(challenges)
    }
    fn bind_tail(&mut self, challenges: &[F128], later: &[F128]) -> TailMessage {
        self.inner.bind_tail(challenges, later)
    }
    fn terminal(&self) -> [Vec<F128>; 3] {
        self.inner.terminal()
    }
    fn local_response(&mut self, tables: &[[F128; 4]], kappa: F128) -> [F128; 4] {
        let n = self.responses.get();
        self.responses.set(n + 1);
        let mut coefficients = self.inner.local_response(tables, kappa);
        if self.corrupt && n == 0 {
            coefficients[0] += F128::ONE;
        }
        coefficients
    }
}

fn fixture() -> (Program, Statement, Execution) {
    let p = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![Component {
            relation: Default::default(),
            witness_words: 1,
            initial: (0..64).map(AffineBit::wire).collect(),
            residual: vec![AffineBit::wire(0)],
            layers: vec![Layer {
                // Two wires guarantee an actual local round after adaptive padding.
                left: vec![AffineBit::default(); 2],
                add: vec![AffineBit::default(); 2],
                right: vec![
                    AffineBit {
                        constant: true,
                        terms: vec![],
                    };
                    2
                ],
            }],
            left: vec![],
            right: vec![vec![
                WordSource::Constant(0),
                WordSource::Constant(0),
                WordSource::Witness(0),
            ]],
        }],
    };
    let s = Statement {
        counts: vec![1],
        public_input: vec![42],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let mut execution = Execution::new(&rcs::prover::CompiledProgram::new(&p, DOMAIN));
    execution.spawn(0, DenseWitness::new(vec![42]));
    (p, s, execution)
}

#[test]
fn single_commitment_end_to_end_and_adversarial_changes() {
    let (p, s, mut execution) = fixture();
    let verifier = rcs::Verifier::new(&p, DOMAIN).unwrap();
    let responses = Rc::new(Cell::new(0));
    execution.set_prover(
        0,
        OverrideProver {
            inner: GenericComponentProver::new(
                rcs::prover::CompiledProgram::new(&p, DOMAIN).component(0),
            ),
            responses: responses.clone(),
            corrupt: false,
        },
    );
    let proof = rcs::prover::prove(&p, &s, &mut execution).unwrap();
    assert!(responses.get() > 0);
    verifier.verify(&s, &proof).unwrap();
    let mut wrong_domain = DOMAIN;
    wrong_domain.0[0] ^= 1;
    assert!(
        rcs::Verifier::new(&p, wrong_domain)
            .unwrap()
            .verify(&s, &proof)
            .is_err()
    );
    let encoded = proof.to_bytes();
    let decoded = rcs::Proof::from_bytes(&encoded).unwrap();
    verifier.verify(&s, &decoded).unwrap();
    let mut wrong = s.clone();
    wrong.public_input[0] ^= 1;
    assert!(verifier.verify(&wrong, &proof).is_err());
    let mut corrupt = proof.clone();
    corrupt.stream[4] += rcs::transcript::ONE;
    assert!(verifier.verify(&s, &corrupt).is_err());
    let mut trailing = proof.clone();
    trailing.stream.push(rcs::transcript::ZERO);
    assert!(verifier.verify(&s, &trailing).is_err());
    let mut merkle = proof;
    merkle.merkle_openings[0][0].leaf[0].0 ^= 1;
    assert!(verifier.verify(&s, &merkle).is_err());
}

#[test]
fn a_custom_sumcheck_response_cannot_bypass_the_shared_verifier() {
    let (p, s, mut execution) = fixture();
    let verifier = rcs::Verifier::new(&p, DOMAIN).unwrap();
    execution.set_prover(
        0,
        OverrideProver {
            inner: GenericComponentProver::new(
                rcs::prover::CompiledProgram::new(&p, DOMAIN).component(0),
            ),
            responses: Rc::new(Cell::new(0)),
            corrupt: true,
        },
    );
    let proof = rcs::prover::prove(&p, &s, &mut execution).unwrap();
    assert!(matches!(
        verifier.verify(&s, &proof),
        Err(rcs::Error::Reduction("Boolean quadratic"))
    ));
}

#[test]
fn mutating_a_prepared_witness_rebuilds_the_packed_inputs() {
    let (p, mut s, mut execution) = fixture();
    let verifier = rcs::Verifier::new(&p, DOMAIN).unwrap();
    let proof = rcs::prover::prove(&p, &s, &mut execution).unwrap();
    verifier.verify(&s, &proof).unwrap();
    execution
        .witness_mut::<DenseWitness>(rcs::prover::witness::Instance {
            component: 0,
            index: 0,
        })
        .words_mut()[0]
        .0 = 99;
    s.public_input[0] = 99;
    let changed = rcs::prover::prove(&p, &s, &mut execution).unwrap();
    verifier.verify(&s, &changed).unwrap();
    assert!(verifier.verify(&s, &proof).is_err());
}

#[test]
fn multiple_instance_blocks_bind_the_last_active_instance_through_the_pcs() {
    use rcs::compiler::{ComponentBuilder, Word};
    let entry = ComponentBuilder::new(0, 0).finish();
    let mut cycle = ComponentBuilder::new(1, 1);
    cycle.call(1, &[Word(0)]);
    cycle.assert_zero(Word(0).bits().bit(0));
    let cycle = cycle.finish();
    let p = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![entry.component, cycle.component],
    };
    let s = Statement {
        counts: vec![1, 513],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let mut execution = Execution::new(&rcs::prover::CompiledProgram::new(&p, DOMAIN));
    let mut root = entry.witness.allocate(&[]);
    let verifier = rcs::Verifier::new(&p, DOMAIN).unwrap();
    entry.witness.complete(&mut root);
    execution.spawn(0, DenseWitness::new(root));
    for _ in 0..513 {
        let mut words = cycle.witness.allocate(&[0]);
        cycle.witness.complete(&mut words);
        execution.spawn(1, DenseWitness::new(words));
    }
    let proof = rcs::prover::prove(&p, &s, &mut execution).unwrap();
    verifier.verify(&s, &proof).unwrap();
    // The self-call tuples still balance. Only the last instance's Boolean constraint fails.
    execution
        .witness_mut::<DenseWitness>(rcs::prover::witness::Instance {
            component: 1,
            index: 512,
        })
        .words_mut()[0]
        .0 = 1;
    let invalid = rcs::prover::prove(&p, &s, &mut execution).unwrap();
    assert!(verifier.verify(&s, &invalid).is_err());
}

#[test]
fn implicit_padding_shrinks_without_resizing_scratch() {
    use primitives::field::F128;
    use rcs::prover::padded::PaddedPolynomial;
    let mut p = PaddedPolynomial::new(
        40,
        [(0, vec![F128::ONE; 65]), (1 << 25, vec![F128::ONE; 3])],
    );
    let lengths = p.allocation_lengths();
    for _ in 0..40 {
        p.bind(F128::Y);
        assert_eq!(p.allocation_lengths(), lengths);
        assert!(p.stored() <= 68);
    }
}
