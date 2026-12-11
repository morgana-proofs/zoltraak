//! Reproduce with RUSTFLAGS='-C target-cpu=native' cargo test --release --locked
//! --lib native_bit_view_projection_and_contraction -- --ignored --nocapture
use super::*;
use crate::description::Relation;
use std::{hint::black_box, time::Instant};

fn median(mut samples: Vec<f64>) -> f64 {
    samples.sort_by(f64::total_cmp);
    samples[samples.len() / 2]
}

fn point(n: usize, salt: u64) -> Vec<F128> {
    (0..n)
        .map(|i| F128::new(salt + 7 * i as u64, 19 + salt))
        .collect()
}

#[test]
#[ignore = "release-only one-thread native versus bit-view projection microbenchmark"]
fn native_bit_view_projection_and_contraction() {
    assert!(
        !cfg!(debug_assertions),
        "run this measurement with --release"
    );
    parallel::set_num_threads(1);
    parallel::init();
    let source = crate::programs::aggregate::program().unwrap();
    let (id, component) = source
        .components
        .iter()
        .enumerate()
        .filter(|(_, c)| {
            matches!(
                c.relation,
                Relation::FieldR1cs { .. } | Relation::MixedR1cs { .. }
            )
        })
        .max_by_key(|(_, c)| c.witness_words)
        .unwrap();
    let source = crate::Program {
        version: crate::PROTOCOL_VERSION,
        entry: 0,
        components: vec![component.clone()],
    };
    let n = 16;
    let frames = vec![
        (0..n)
            .map(|instance| {
                (0..component.witness_words)
                    .map(|word| {
                        (u64::from(word) + 37 * instance as u64 + 1)
                            .wrapping_mul(0x93b9ab7de4752fc1)
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>(),
    ];
    let st = Statement {
        counts: vec![n as u32],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    for bits in [false, true] {
        let profile = Profile {
            boolean: BooleanBackend::Rmfe16,
            ..Default::default()
        };
        let p = if bits {
            SparseProgram::from_rcs_bits(&source, profile)
        } else {
            SparseProgram::from_rcs(&source, profile)
        }
        .unwrap();
        let entries = p.tensor.len();
        let p = p.compile().unwrap();
        let (header, words) = pack_frames(&p, &frames, vec![]).unwrap();
        let key = Verifier::new(p).unwrap();
        let shape = Shape::new(&key, &st, &header).unwrap();
        let parts = tables::scatter(&shape, &words);
        let y = point(shape.y(), 11);
        let z = point(shape.z(), 13);
        let weights = eq_table(&y);
        let projection = tables::InstanceProjection::new(&y);
        let ops = tensor::Operands {
            native: scalars(&point(shape.a(), 17)),
            boolean: scalars(&point(shape.a(), 19)),
            slot: scalars(&point(shape.slot_bits, 23)),
            gamma: scalars(&point(shape.program.tuple_words as usize, 29)),
            scales: std::array::from_fn(|i| E::new(i as u64 + 37, 41)),
        };
        let mut projection_ms = Vec::new();
        let mut universal_ms = Vec::new();
        for trial in 0..8 {
            let start = Instant::now();
            let projected: Vec<_> = parts
                .iter()
                .map(|part| part.projections(&weights, &projection, part.input.len()))
                .collect();
            black_box(&projected);
            let projected_ms = start.elapsed().as_secs_f64() * 1000.0;
            drop(projected);
            let mut transcript = ProverState::from_label(b"native bit-view contraction benchmark");
            let start = Instant::now();
            black_box(super::universal(
                &mut transcript,
                &shape,
                &parts,
                &ops,
                &y,
                &z,
            ));
            let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
            if trial != 0 {
                projection_ms.push(projected_ms);
                universal_ms.push(elapsed_ms);
            }
        }
        println!(
            "aggregate component={id} instances={n} bit_view={bits} frame_words={} input_columns={} input_bits={} entries={entries} projection_ms={:.3} universal_total_ms={:.3}",
            component.witness_words,
            parts[0].input.len(),
            shape.x(),
            median(projection_ms),
            median(universal_ms)
        );
    }
}
