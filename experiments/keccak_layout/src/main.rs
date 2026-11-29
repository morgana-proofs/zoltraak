use keccak_layout_experiment as exp;
use serde_json::{Value, json};
use std::time::Instant;

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../../../examples/validation/profile.rs"]
mod profile;

#[derive(Default)]
struct Measurements {
    samples: Vec<Value>,
    proof: Option<verifier::Proof>,
    verify_ms: f64,
    spans: Value,
    profile_sample: Value,
    memory: Value,
}

struct Pass {
    proof: verifier::Proof,
    sample: Value,
    memory: Value,
}

fn flat_pass(inputs: &[exp::State], outputs: &[exp::State], statement: verifier::Digest) -> Pass {
    let total = Instant::now();
    let started = Instant::now();
    let cache = exp::native::Cache::generate(inputs);
    let witness_ms = started.elapsed().as_secs_f64() * 1e3;
    let started = Instant::now();
    let mut scratch = exp::flat::Scratch::new(inputs.len());
    let proof = exp::flat::prove(&cache, inputs, outputs, statement, &mut scratch);
    let prove_ms = started.elapsed().as_secs_f64() * 1e3;
    let total_ms = total.elapsed().as_secs_f64() * 1e3;
    Pass {
        proof,
        sample: json!({"witness_ms":witness_ms,"prove_ms":prove_ms,"total_ms":total_ms}),
        memory: json!({"witness_cache_bytes":cache.bytes(),"reusable_scratch_bytes":scratch.bytes(),"persistent_boundary_bytes":0,"note":"Excludes bounded transient RMFE/public-weight maps, proof storage, and caller-owned input/output fixtures"}),
    }
}

fn lean_pass(
    inputs: &[exp::State],
    outputs: &[exp::State],
    statement: verifier::Digest,
    depth: usize,
) -> Pass {
    let total = Instant::now();
    let started = Instant::now();
    let cache = exp::baseline::Cache::generate(inputs, depth);
    let witness_ms = started.elapsed().as_secs_f64() * 1e3;
    let started = Instant::now();
    let proof = exp::baseline::prove(&cache, outputs, statement);
    let prove_ms = started.elapsed().as_secs_f64() * 1e3;
    let total_ms = total.elapsed().as_secs_f64() * 1e3;
    let shape = cache.shape;
    let written = inputs.len().div_ceil(512);
    let held = written + usize::from(written < shape.n_blocks());
    let cache_bytes = held * 25 * 1600 * 8 * 8;
    let row = 2 * 1600;
    let rows = 1usize << (shape.n_log() - 8 + shape.seg_log());
    let core_scratch = (rows * row + rows * row / 2 + (row << shape.seg_log())) * 8;
    Pass {
        proof,
        sample: json!({"witness_ms":witness_ms,"prove_ms":prove_ms,"total_ms":total_ms}),
        memory: json!({"witness_cache_bytes":cache_bytes,"core_scratch_bytes":core_scratch,"persistent_boundary_bytes":cache.committed.len()*8,"note":"Cache/core scratch derived from upstream Extent/Scratch allocations; excludes transient maps/tables, proof storage and fixtures"}),
    }
}

fn median(samples: &[Value], key: &str) -> f64 {
    let mut values = samples
        .iter()
        .map(|v| v[key].as_f64().unwrap())
        .collect::<Vec<_>>();
    values.sort_by(f64::total_cmp);
    let n = values.len();
    if n % 2 == 0 {
        (values[n / 2 - 1] + values[n / 2]) / 2.
    } else {
        values[n / 2]
    }
}

fn finish(stats: Measurements) -> Value {
    let proof = stats.proof.as_ref().unwrap();
    let bytes = proof.to_bytes();
    json!({"verified":true,"proof_bytes":bytes.len(),"proof_hash":keccak256::hash(&bytes),"proof_scalars":proof.stream.len(),"samples":stats.samples,"medians":{"witness_ms":median(&stats.samples,"witness_ms"),"prove_ms":median(&stats.samples,"prove_ms"),"total_ms":median(&stats.samples,"total_ms")},"verification_once_ms":stats.verify_ms,"profile":stats.spans,"profile_sample":stats.profile_sample,"memory":stats.memory})
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (mut count, mut repeats, mut depth, mut seed) =
        (1usize, 7usize, 24usize, 0x123456789abcdefu64);
    let (mut trace, mut backend) = (false, String::from("both"));
    let mut args = std::env::args().skip(1);
    while let Some(key) = args.next() {
        match key.as_str() {
            "--count" => count = args.next().ok_or("count")?.parse()?,
            "--repeats" => repeats = args.next().ok_or("repeats")?.parse()?,
            "--depth" => depth = args.next().ok_or("depth")?.parse()?,
            "--seed" => seed = args.next().ok_or("seed")?.parse()?,
            "--backend" => backend = args.next().ok_or("backend")?,
            "--profile" => trace = true,
            _ => return Err(format!("unknown argument {key}").into()),
        }
    }
    assert!(count > 0 && repeats > 0 && ["both", "flat", "leanvm"].contains(&backend.as_str()));
    assert!(depth > 0 && 24usize.is_multiple_of(depth));
    parallel::set_num_threads(1);
    parallel::init();
    let (inputs, outputs) = exp::fixtures(count, seed);
    let statement = exp::protocol::fixture_digest(&inputs, &outputs);
    let (mut flat, mut lean) = (Measurements::default(), Measurements::default());
    for run in 0..=repeats + usize::from(trace) {
        let profile_run = run > repeats;
        for is_flat in if run % 2 == 0 {
            [false, true]
        } else {
            [true, false]
        } {
            if (is_flat && backend == "leanvm") || (!is_flat && backend == "flat") {
                continue;
            }
            let profiler = profile::Profile::default();
            let _guard = profile_run.then(|| tracing::subscriber::set_default(profiler.clone()));
            let pass = if is_flat {
                flat_pass(&inputs, &outputs, statement)
            } else {
                lean_pass(&inputs, &outputs, statement, depth)
            };
            let stats = if is_flat { &mut flat } else { &mut lean };
            if let Some(expected) = &stats.proof {
                assert_eq!(
                    expected, &pass.proof,
                    "all repetitions must equal the verified proof"
                );
            } else {
                let started = Instant::now();
                if is_flat {
                    exp::verify::flat(&inputs, &outputs, &pass.proof)
                } else {
                    exp::baseline::verify(&inputs, &outputs, &pass.proof, depth)
                }
                .map_err(|e| {
                    format!(
                        "{} verification: {e}",
                        if is_flat { "flat" } else { "leanvm" }
                    )
                })?;
                stats.verify_ms = started.elapsed().as_secs_f64() * 1e3;
                stats.proof = Some(pass.proof);
                stats.memory = pass.memory;
            }
            if profile_run {
                stats.spans = profiler.report();
                stats.profile_sample = pass.sample;
            } else if run > 0 {
                stats.samples.push(pass.sample);
            }
        }
    }
    let flat = (backend != "leanvm").then(|| finish(flat));
    let lean = (backend != "flat").then(|| finish(lean));
    let ratio = flat.as_ref().zip(lean.as_ref()).map(|(f, l)| {
        f["medians"]["total_ms"].as_f64().unwrap() / l["medians"]["total_ms"].as_f64().unwrap()
    });
    println!(
        "{}",
        serde_json::to_string(
            &json!({"schema":1,"experiment":"Keccak layout oracle reduction","scope":"Full24-round permutation reduction, native witness generation, output-claim construction, and necessary linear/input-opening reductions; PCS/commitments excluded; input/output oracles checked independently outside timing","count":count,"logical_instances":1usize<<exp::instance_vars(count),"threads":1,"repeats":repeats,"seed":seed,"allocator":"LeanVM Jemalloc","reference_depth":depth,"candidate_depth":24,"fixture_hash":statement.0,"paired_order":"alternating; separate profiled pass excluded from medians","flat_over_leanvm":ratio,"flat":flat,"leanvm":lean})
        )?
    );
    Ok(())
}
