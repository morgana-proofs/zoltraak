#![cfg(all(feature = "prover", not(feature = "flock")))]

use primitives::field::F128;
use rcs::description::{AffineBit, Layer, WordSource};
use rcs::prover::gkr::{PowerField, QuadraticLayerProver, TailMessage, witness::PackedInputs};
use rcs::prover::witness::{
    ComponentProver, ComponentWitness, DenseWitness, GenericComponentProver,
};
use rcs::prover::{CompiledProgram, Execution};
use rcs::{Component, Digest, Program, Statement};
use std::{cell::RefCell, rc::Rc, sync::Arc};

struct LocalComponent {
    inner: GenericComponentProver,
    calls: Rc<RefCell<[usize; 6]>>,
}
struct LocalLayer {
    inner: Box<dyn QuadraticLayerProver>,
    calls: Rc<RefCell<[usize; 6]>>,
}
impl ComponentProver for LocalComponent {
    fn prepare(
        &mut self,
        w: &mut [Box<dyn ComponentWitness>],
        c: &Component,
        l: &rcs::description::Layout,
    ) {
        self.inner.prepare(w, c, l)
    }
    fn layer(&mut self, index: usize) -> Box<dyn QuadraticLayerProver> {
        Box::new(LocalLayer {
            inner: self.inner.layer(index),
            calls: self.calls.clone(),
        })
    }
    fn inputs(&self) -> Arc<dyn PackedInputs> {
        self.inner.inputs()
    }
    fn invalidate(&mut self) {
        self.inner.invalidate()
    }
}
impl QuadraticLayerProver for LocalLayer {
    fn is_zero(&self) -> bool {
        self.inner.is_zero()
    }
    fn product(&mut self, w: &[F128], p: &[F128]) -> [F128; 47] {
        self.calls.borrow_mut()[0] += 1;
        self.inner.product(w, p)
    }
    fn skip(&mut self, f: Arc<PowerField>, s: F128) -> Vec<F128> {
        self.calls.borrow_mut()[1] += 1;
        self.inner.skip(f, s)
    }
    fn start_tail(&mut self, r: &[F128]) -> TailMessage {
        self.calls.borrow_mut()[2] += 1;
        self.inner.start_tail(r)
    }
    fn bind_tail(&mut self, r: &[F128], p: &[F128]) -> TailMessage {
        self.calls.borrow_mut()[3] += 1;
        self.inner.bind_tail(r, p)
    }
    fn terminal(&self) -> [Vec<F128>; 3] {
        self.calls.borrow_mut()[4] += 1;
        self.inner.terminal()
    }
    fn local_response(&mut self, t: &[[F128; 4]], k: F128) -> [F128; 4] {
        self.calls.borrow_mut()[5] += 1;
        self.inner.local_response(t, k)
    }
}

#[test]
fn shared_r1cs_jobs_and_non_send_callbacks_produce_the_identical_proof() {
    parallel::set_num_threads(4);
    parallel::init();
    let components = [1usize, 7, 65, 129, 1025]
        .into_iter()
        .enumerate()
        .map(|(c, width)| {
            let port = vec![WordSource::Constant(0), WordSource::Constant(c as u64)];
            Component {
                relation: Default::default(),
                witness_words: 2,
                initial: (0..128).map(AffineBit::wire).collect(),
                layers: vec![Layer {
                    left: (0..width)
                        .map(|j| AffineBit::wire((j % 64) as u32))
                        .collect(),
                    right: (0..width)
                        .map(|j| {
                            AffineBit::wire(((j + 3) % 64) as u32)
                                .xor(AffineBit::constant(j % 2 == 0))
                        })
                        .collect(),
                    add: (0..width)
                        .map(|j| AffineBit::wire((64 + j % 64) as u32))
                        .collect(),
                }],
                residual: (0..width).map(|j| AffineBit::wire(j as u32)).collect(),
                left: if c == 0 { vec![] } else { vec![port.clone()] },
                right: vec![port],
            }
        })
        .collect();
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components,
    };
    let domain = Digest([39; 32]);
    let verifier = rcs::Verifier::new(&program, domain).unwrap();
    let statement = Statement {
        counts: vec![1, 3, 17, 257, 0],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let compiled = CompiledProgram::new(&program, domain);
    let mut execution = Execution::new(&compiled);
    for (c, &count) in statement.counts.iter().enumerate() {
        execution.spawn_batch(c, count as usize, |i| {
            let input = (i as u64 + 17 * c as u64 + 3).wrapping_mul(0x9e3779b97f4a7c15);
            DenseWitness::new(vec![
                input,
                input & (input.rotate_right(3) ^ 0x5555555555555555),
            ])
        });
    }
    let builtin = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &builtin).unwrap();
    let calls = Rc::new(RefCell::new([0; 6]));
    for c in 0..program.components.len() {
        execution.set_prover(
            c,
            LocalComponent {
                inner: GenericComponentProver::new(compiled.component(c)),
                calls: calls.clone(),
            },
        );
    }
    let local = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &local).unwrap();
    assert_eq!(builtin.to_bytes(), local.to_bytes());
    let calls = *calls.borrow();
    assert_eq!(&calls[..3], &[4, 4, 4]);
    assert_eq!(calls[4], 4);
    assert!(calls[3] > 0 && calls[5] > 0);
    // A mixture of built-in jobs and custom callbacks uses the same transcript.
    for c in [0, 2] {
        execution.set_prover(c, GenericComponentProver::new(compiled.component(c)));
    }
    let mixed = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &mixed).unwrap();
    assert_eq!(builtin.to_bytes(), mixed.to_bytes());
}
