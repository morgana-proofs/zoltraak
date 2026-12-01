#![cfg(all(feature = "prover", not(feature = "flock")))]

use rcs::description::{AffineBit, WordSource};
use rcs::prover::gkr::{QuadraticLayerProver, witness::PackedInputs};
use rcs::prover::witness::{
    ComponentProver, ComponentWitness, DenseWitness, GenericComponentProver,
};
use rcs::prover::{CompiledProgram, Execution, ProverState};
use rcs::transcript::{ONE, ProofTranscript, ZERO, eq_kernel};
use rcs::{Digest, E, Program, Statement};
use std::{cell::RefCell, rc::Rc, sync::Arc};

const DOMAIN: Digest = Digest([11; 32]);

struct LocalOverride {
    inner: GenericComponentProver,
    calls: Rc<RefCell<Vec<usize>>>,
}
impl ComponentProver for LocalOverride {
    fn prepare(
        &mut self,
        w: &mut [Box<dyn ComponentWitness>],
        c: &rcs::Component,
        l: &rcs::description::Layout,
    ) {
        self.inner.prepare(w, c, l);
    }
    fn layer(&mut self, index: usize) -> Box<dyn QuadraticLayerProver> {
        self.calls.borrow_mut().push(index);
        self.inner.layer(index)
    }
    fn inputs(&self) -> Arc<dyn PackedInputs> {
        self.inner.inputs()
    }
    fn invalidate(&mut self) {
        self.inner.invalidate()
    }
}

#[test]
fn shared_rounds_bind_separate_witnesses_through_small_and_large_instance_domains() {
    parallel::set_num_threads(1);
    let mut components = (0..3)
        .map(|_| rcs::programs::keccak::permutation_component())
        .collect::<Vec<_>>();
    // Distinct affine entries, with the same round maps and independently
    // committed outputs. Unequal populations leave holes inside packed blocks.
    components[1].initial[1599] = AffineBit::constant(true);
    components[2].initial[37] = AffineBit::wire(1703).xor(AffineBit::constant(true));
    components.push(
        rcs::compiler::ComponentBuilder::new(3, 1)
            .finish()
            .component,
    );
    for (c, component) in components.iter_mut().enumerate() {
        // Balanced disconnected calls let the oracle test vary populations
        // independently; the separate entry component is called once.
        let port = vec![WordSource::Constant(0), WordSource::Constant(c as u64)];
        component.left = vec![port.clone()];
        component.right = vec![port];
    }
    components.push(
        rcs::compiler::ComponentBuilder::new(4, 0)
            .finish()
            .component,
    );
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 4,
        components,
    };
    let compiled = CompiledProgram::new(&program, DOMAIN);
    let verifier = rcs::Verifier::new(&program, DOMAIN).unwrap();
    for counts in [
        [0u32, 1, 17, 257],
        [1u32, 1, 1, 257],
        [15, 16, 17, 3],
        [113, 64, 64, 3], // 256 pooled slots with an interior inactive suffix.
        [127, 128, 129, 1025],
        [511, 512, 513, 1],
    ] {
        let mut counts = counts.to_vec();
        counts.push(1);
        let statement = Statement {
            counts: counts.to_vec(),
            public_input: vec![],
            initial_ram: vec![],
            final_ram: vec![],
            read_once: vec![],
            log_inv_rate: 1,
        };
        let layout = verifier.layout(&statement).unwrap();
        assert_eq!(
            layout.gkr.shared_keccak.as_ref().unwrap().members.len(),
            counts[..3].iter().filter(|&&n| n != 0).count()
        );
        let mut execution = Execution::new(&compiled);
        for (c, component) in program.components.iter().enumerate() {
            execution.spawn_batch(c, counts[c] as usize, |i| {
                let mut words = (0..component.witness_words)
                    .map(|j| {
                        (i as u64 * 71 + 13 * c as u64 + u64::from(j) + 3)
                            .wrapping_mul(0x9e3779b97f4a7c15)
                    })
                    .collect::<Vec<_>>();
                if c < 3 {
                    let mut state = [0u64; 25];
                    for (j, row) in component.initial[..1600].iter().enumerate() {
                        let bit = row.terms.iter().fold(row.constant, |b, &i| {
                            b ^ (words[i as usize / 64] >> (i % 64) & 1 != 0)
                        });
                        state[j / 64] |= u64::from(bit) << (j % 64);
                    }
                    keccak256::keccak_f(&mut state);
                    words[..25].copy_from_slice(&state);
                }
                if c == 4 {
                    words[0] = 0;
                }
                DenseWitness::new(words)
            });
        }
        let mut writer = ProverState::from_label(b"shared-keccak-oracle");
        let expected =
            rcs::prover::gkr::prove(&mut writer, &program, &statement, &layout, &mut execution);
        let proof = writer.into_proof();
        let stats = execution.shared_keccak_statistics().unwrap();
        assert_eq!(
            stats.blocks,
            (counts[..3]
                .iter()
                .map(|&n| (n as usize).div_ceil(16))
                .sum::<usize>())
            .div_ceil(32)
        );
        assert_eq!(proof.stream[0], ONE);
        let check = |proof: &rcs::Proof| {
            let mut reader = ProofTranscript::new(
                proof,
                Digest(keccak256::hash(b"shared-keccak-oracle")),
                Digest([0; 32]),
                true,
            );
            let maps = rcs::verifier::coefficients::PreparedBoundaryMaps::new(&program);
            let claim =
                rcs::verifier::gkr::verify(&mut reader, &program, &statement, &layout, &maps)?;
            reader.finish()?;
            Ok::<_, rcs::Error>(claim)
        };
        let got = check(&proof).unwrap();
        assert_eq!(got.point, expected.point);
        assert_eq!(got.values, expected.values);
        let (word, rest) = got.point.split_at(layout.x - 6);
        let (instance, component) = rest.split_at(layout.y);
        let words = eq_kernel(word);
        let instances = eq_kernel(instance);
        let components = eq_kernel(component);
        let mut values = [ZERO; 64];
        for (c, state) in execution.components.iter().enumerate() {
            for (i, witness) in state.instances.iter().enumerate() {
                let scale = instances[i] * components[c];
                for (j, w) in witness.words().iter().enumerate() {
                    let scale = scale * words[j];
                    for (b, out) in values.iter_mut().enumerate() {
                        if w.0 >> b & 1 != 0 {
                            *out += scale;
                        }
                    }
                }
            }
        }
        assert_eq!(got.values, values, "{counts:?}");
        for index in [0, 1, proof.stream.len() - 1] {
            let mut forged = proof.clone();
            forged.stream[index] += ONE;
            assert!(
                check(&forged).is_err(),
                "corrupt scalar {index}, {counts:?}"
            );
        }
        let mut forged = proof.clone();
        forged.stream[0] = E::new(2, 0);
        assert!(check(&forged).is_err());
    }
}

#[test]
fn custom_non_send_prover_disables_grouping_and_restoring_it_rebuilds_the_cache() {
    parallel::set_num_threads(1);
    let mut components = (0..2)
        .map(|_| rcs::programs::keccak::permutation_component())
        .collect::<Vec<_>>();
    for (id, component) in components.iter_mut().enumerate() {
        let port = vec![WordSource::Constant(0), WordSource::Constant(id as u64)];
        component.left = vec![port.clone()];
        component.right = vec![port];
    }
    let entry = rcs::compiler::ComponentBuilder::new(2, 0).finish();
    components.push(entry.component);
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 2,
        components,
    };
    let compiled = CompiledProgram::new(&program, DOMAIN);
    let verifier = rcs::Verifier::new(&program, DOMAIN).unwrap();
    let mut execution = Execution::new(&compiled);
    for id in 0..2 {
        let input = [id as u64 + 1; 25];
        let mut output = input;
        keccak256::keccak_f(&mut output);
        execution.spawn(
            id,
            DenseWitness::new(output.into_iter().chain(input).collect()),
        );
    }
    let mut words = entry.witness.allocate(&[]);
    entry.witness.complete(&mut words);
    execution.spawn(2, DenseWitness::new(words));
    let statement = Statement {
        counts: vec![1, 1, 1],
        public_input: Vec::new(),
        initial_ram: Vec::new(),
        final_ram: Vec::new(),
        read_once: Vec::new(),
        log_inv_rate: 1,
    };
    let grouped = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &grouped).unwrap();
    assert_eq!(execution.shared_keccak_statistics().unwrap().blocks, 1);
    let plan = execution.compiled().component(0);
    let calls = Rc::new(RefCell::new(Vec::new()));
    execution.set_prover(
        0,
        LocalOverride {
            inner: GenericComponentProver::new(plan.clone()),
            calls: calls.clone(),
        },
    );
    let separate = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &separate).unwrap();
    assert!(execution.shared_keccak_statistics().is_none());
    assert_eq!(*calls.borrow(), (0..24).rev().collect::<Vec<_>>());
    execution.set_prover(0, GenericComponentProver::new(plan));
    let again = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &again).unwrap();
    assert_eq!(grouped.to_bytes(), again.to_bytes());
}
