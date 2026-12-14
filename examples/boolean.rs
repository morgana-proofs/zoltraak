//! Compare Boolean profiles on a mixer with one public read-once cell per instance.
#[cfg(feature = "bench")]
#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

#[path = "support/boolean.rs"]
mod boolean;
#[path = "support/profile.rs"]
mod profile;

use rcs::verifier::{BooleanBackend, Profile, pack_frames};
use rcs::{Program, Statement, Verifier};
use serde_json::json;
use std::time::Instant;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (mut log_count, mut rounds, mut repeats, mut threads) = (14usize, 32usize, 3usize, 1usize);
    let mut backend = String::from("rmfe16");
    let (mut trace, mut bare) = (false, false);
    let mut log_inv_rate = 1u32;
    let mut args = std::env::args().skip(1);
    while let Some(key) = args.next() {
        match key.as_str() {
            "--log-count" => log_count = args.next().ok_or("log count")?.parse()?,
            "--rounds" => rounds = args.next().ok_or("rounds")?.parse()?,
            "--repeats" => repeats = args.next().ok_or("repeats")?.parse()?,
            "--threads" => threads = args.next().ok_or("threads")?.parse()?,
            "--backend" => backend = args.next().ok_or("backend")?,
            "--profile" => trace = true,
            "--bare" => bare = true,
            "--log-inv-rate" => log_inv_rate = args.next().ok_or("rate")?.parse()?,
            _ => return Err(format!("unknown option {key}").into()),
        }
    }
    if log_count > Profile::default().y_max as usize || threads == 0 || repeats == 0 {
        return Err("expected a supported instance count and positive threads and repeats".into());
    }
    parallel::set_num_threads(threads);
    parallel::init();
    let boolean = match backend.as_str() {
        "ordinary" => BooleanBackend::Ordinary,
        "rmfe16" => BooleanBackend::Rmfe16,
        "rs64" => BooleanBackend::Rs64,
        _ => return Err(format!("unknown backend {backend}").into()),
    };
    let count = 1usize << log_count;
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![boolean::entry(), boolean::mixer(rounds, bare, false)],
    };
    let key = Verifier::new(rcs::verifier::Program::from_rcs(
        &program,
        Profile {
            boolean,
            ..Default::default()
        },
    )?)?;
    // Every run proves a different input, so no run repeats another's proof of work.
    let cell =
        |run: usize, i: usize| ((i + 1 + run * count) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let statement = |run: usize| Statement {
        counts: vec![1, count as u32],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: (0..if bare { 0 } else { count })
            .map(|i| vec![cell(run, i)])
            .collect(),
        log_inv_rate,
    };
    let frames = |run: usize| {
        vec![
            vec![vec![0]],
            (0..count)
                .map(|i| boolean::frame(rounds, i, cell(run, i), false))
                .collect::<Vec<_>>(),
        ]
    };
    // One warm-up, then every run is timed, with its own span totals.
    let mut runs = Vec::new();
    let mut shape = json!({});
    for run in 0..=repeats {
        let statement = statement(run);
        let start = Instant::now();
        let frames = frames(run);
        let witness_ms = start.elapsed().as_secs_f64() * 1000.;
        let start = Instant::now();
        let (header, words) = pack_frames(key.program(), &frames, vec![])?;
        let pack_ms = start.elapsed().as_secs_f64() * 1000.;
        drop(frames);
        let profile = profile::Profile::default();
        let guard = trace.then(|| tracing::subscriber::set_default(profile.clone()));
        let start = Instant::now();
        let proof = key.prove(&statement, &header, &words)?;
        let prove_ms = start.elapsed().as_secs_f64() * 1000.;
        drop(guard);
        let start = Instant::now();
        key.verify(&statement, &header, &proof)?;
        let verify_ms = start.elapsed().as_secs_f64() * 1000.;
        if run == 0 {
            let stack = usize::from(header.word_bits).max(leanvm_verifier::MIN_STACKED_LOG);
            let whir = leanvm_verifier::derive_config(stack, log_inv_rate as usize)
                .map_err(|e| format!("{e:?}"))?;
            shape = json!({
                "witness_words": words.len(), "stack_log": stack, "whir_queries": whir.queries,
                "whir_rates": whir.log_inv_rates, "whir_folds": whir.folds
            });
        } else {
            runs.push(json!({
                "witness_ms": witness_ms, "pack_ms": pack_ms, "prove_ms": prove_ms,
                "verify_ms": verify_ms, "proof_bytes": proof.len(),
                "profile": profile.report()
            }));
        }
    }
    println!(
        "{}",
        json!({
            "backend": backend, "instances": count, "and_gates": 64 * rounds, "threads": threads,
            "bare": bare, "log_inv_rate": log_inv_rate, "shape": shape, "runs": runs
        })
    );
    Ok(())
}
