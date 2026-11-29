use crate::{
    Args, ceil_log,
    measure::{self, Clock, Stages},
    word,
};
use primitives::{field::F128, multilinear::eq_table};
use rcs::description::{AffineBit, Layer, Layout};
use rcs::prover::{Execution, ProverState, witness::DenseWitness};
use rcs::{Component, E, Program, Proof, Statement};
use serde_json::json;

fn component(bits: usize) -> Component {
    Component {
        witness_words: bits.div_ceil(64) as u32,
        initial: (0..bits as u32).map(AffineBit::wire).collect(),
        residual: (0..bits as u32).map(AffineBit::wire).collect(),
        left: Vec::new(),
        right: Vec::new(),
        layers: vec![Layer {
            add: vec![AffineBit::default(); bits],
            left: (0..bits).map(|i| AffineBit::wire(i as u32)).collect(),
            right: (0..bits)
                .map(|i| AffineBit::wire(i as u32).xor(AffineBit::constant(true)))
                .collect(),
        }],
    }
}

fn layout(program: &Program, counts: &[u32], a: &Args) -> Layout {
    let x = ceil_log(
        program
            .components
            .iter()
            .flat_map(|c| {
                [
                    c.witness_words as usize * 64,
                    c.initial.len(),
                    c.residual.len(),
                ]
                .into_iter()
                .chain(c.layers.iter().map(|l| l.left.len()))
            })
            .max()
            .unwrap(),
    )
    .max(6);
    let y = a.y_log.unwrap_or(ceil_log(a.count));
    let z = a.z_log.unwrap_or(ceil_log(program.components.len()));
    assert!(y >= ceil_log(a.count) && z >= ceil_log(program.components.len()));
    let mut words = 0;
    let mut offsets = Vec::new();
    for (c, &n) in program.components.iter().zip(counts) {
        offsets.push(words);
        words += c.witness_words as usize * n as usize;
    }
    Layout {
        x,
        y,
        z,
        product: Default::default(),
        depth: program
            .components
            .iter()
            .map(|c| c.layers.len())
            .max()
            .unwrap(),
        tuple_words: 2,
        words,
        offsets,
        stack_log: ceil_log(words).max(leanvm_verifier::MIN_STACKED_LOG),
    }
}

fn native(x: E) -> F128 {
    F128::new(x.c0, x.c1)
}
fn scalar(x: F128) -> E {
    E::new(x.c0, x.c1)
}

fn authenticate(data: &[Vec<Vec<u64>>], layout: &Layout, claim: &rcs::claims::SliceClaim) {
    let point = claim.point.iter().copied().map(native).collect::<Vec<_>>();
    let word_vars = layout.x - 6;
    let instance_vars = rcs::verifier::gkr::instance_vars(layout);
    let x = eq_table(&point[..word_vars]);
    let y = eq_table(&point[word_vars..word_vars + instance_vars]);
    let z = eq_table(&point[word_vars + instance_vars..]);
    let mut expected = [F128::ZERO; 64];
    for (c, instances) in data.iter().enumerate() {
        for (i, words) in instances.iter().enumerate() {
            for (j, &word) in words.iter().enumerate() {
                let weight = x[j] * y[i] * z[c];
                let mut word = word;
                while word != 0 {
                    expected[word.trailing_zeros() as usize] += weight;
                    word &= word - 1;
                }
            }
        }
    }
    assert_eq!(claim.values, expected.map(scalar));
}

pub fn run(a: &Args) -> serde_json::Value {
    let raw_keccak = a.mode == "rcs-keccak";
    let (program, data, fixture_hash) = if raw_keccak {
        let inputs = crate::inputs(a);
        let outputs = crate::outputs(&inputs);
        let data = vec![
            outputs
                .iter()
                .zip(&inputs)
                .map(|(o, i)| o.iter().chain(i).copied().collect::<Vec<_>>())
                .collect::<Vec<_>>(),
        ];
        (
            Program {
                version: 4,
                entry: 0,
                components: vec![rcs::programs::keccak::permutation_component()],
            },
            data,
            crate::data_hash(&inputs),
        )
    } else {
        assert!(a.bits >= 64 && a.bits.is_power_of_two());
        let nwords = a.bits / 64;
        let split = (0..a.components)
            .map(|c| {
                (0..a.count)
                    .map(|i| {
                        (0..nwords)
                            .map(|w| word(((i * a.components + c) * nwords + w) as u64, a.seed))
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let data = if a.united {
            vec![
                (0..a.count)
                    .map(|i| split.iter().flat_map(|c| c[i].iter().copied()).collect())
                    .collect(),
            ]
        } else {
            split
        };
        let widths = if a.united {
            vec![a.bits * a.components]
        } else {
            vec![a.bits; a.components]
        };
        let bytes = (0..a.count)
            .flat_map(|i| {
                (0..a.components * nwords).flat_map(move |j| {
                    word((i * a.components * nwords + j) as u64, a.seed).to_le_bytes()
                })
            })
            .collect::<Vec<_>>();
        (
            Program {
                version: 4,
                entry: 0,
                components: widths.into_iter().map(component).collect(),
            },
            data,
            crate::hex(&keccak256::hash(&bytes)),
        )
    };
    program.validate().unwrap();
    let counts = vec![a.count as u32; program.components.len()];
    let layout = layout(&program, &counts, a);
    let statement = Statement {
        counts,
        public_input: Vec::new(),
        initial_ram: Vec::new(),
        final_ram: Vec::new(),
        read_once: Vec::new(),
        log_inv_rate: 1,
    };
    let label = format!(
        "rcs-validation/{}/{}/{}/{}/{}/{}/{}",
        a.mode, a.count, a.bits, a.components, a.united, layout.y, layout.z
    );
    let clock = Clock::start();
    let compiled = rcs::prover::CompiledProgram::new(&program);
    let compile = clock.elapsed();
    let (proof, timings) = measure::run(
        a.repeats,
        || {
            let clock = Clock::start();
            let load_clock = Clock::start();
            let mut execution = Execution::new(&compiled);
            for (c, instances) in data.iter().enumerate() {
                execution.spawn_batch(c, instances.len(), |i| {
                    DenseWitness::new(instances[i].clone())
                });
            }
            let instances = load_clock.elapsed();
            let packed_clock = Clock::start();
            execution.prepare(&program, &layout);
            let packed = packed_clock.elapsed();
            let prepare = clock.elapsed();
            let mut ps = ProverState::from_label(label.as_bytes());
            let clock = Clock::start();
            let _ = rcs::prover::gkr::prove(&mut ps, &program, &statement, &layout, &mut execution);
            let core = clock.elapsed();
            let mut stages = Stages::new();
            stages.insert("prepare_witness", prepare);
            stages.insert("instance_allocation", instances);
            stages.insert("packed_witness", packed);
            stages.insert("core_reduction", core);
            (ps.into_proof(), stages)
        },
        |proof: &Proof| {
            let mut transcript = rcs::transcript::ProofTranscript::new(
                proof,
                rcs::Digest(keccak256::hash(label.as_bytes())),
                rcs::Digest([0; 32]),
                true,
            );
            let claim =
                rcs::verifier::gkr::verify(&mut transcript, &program, &statement, &layout).unwrap();
            for claim in &claim {
                authenticate(&data, &layout, claim);
            }
            transcript.finish().unwrap();
        },
    );
    json!({"scope":"Quadratic Boolean GKR and affine boundary openings; witness preparation separate; PCS and permutation excluded",
        "compile_once":compile,"compiled_xors":compiled.xor_count(),"compiled_stats":(0..program.components.len()).map(|c| compiled.component(c).statistics()).collect::<Vec<_>>(),"fixture_hash":fixture_hash,"live_instances":a.count,"components":program.components.len(),
        "united":a.united,"live_input_bits":data.iter().flatten().map(|w| w.len()*64).sum::<usize>(),
        "wire_log":layout.x,"instance_log":layout.y,"component_log":layout.z,"logical_input_bits":1usize<<layout.bit_vars(),
        "layers":layout.depth,"boundary_openings":1+usize::from(rcs::boolean::needs_boundary_opening(&program)),"proof_bytes":proof.to_bytes().len(),"proof_hash":crate::proof_hash(&proof),
        "and_positions_per_instance":program.components.iter().flat_map(|c| &c.layers).map(|l| l.left.len()).sum::<usize>(),
        "instance_blocks":a.count.div_ceil(512),"gkr_instance_log":rcs::verifier::gkr::instance_vars(&layout),
        "timings":timings,"verified":true})
}
