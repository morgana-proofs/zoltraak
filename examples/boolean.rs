//! A proof that is almost all Boolean rows: many instances of one mixing
//! circuit, each bound to a public read-once cell. Times the Boolean profiles.
#[cfg(feature = "bench")]
#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

#[path = "support/profile.rs"]
mod profile;

use rcs::compiler::{CompiledComponent, ComponentBuilder};
use rcs::verifier::{BooleanBackend, Profile, pack_frames};
use rcs::{Program, Statement, Verifier};
use serde_json::json;
use std::time::Instant;

/// `rounds` rounds of 64 AND gates on one 64-bit word.
fn mixer(rounds: usize) -> (CompiledComponent, rcs::compiler::Word, rcs::compiler::Word) {
    let mut b = ComponentBuilder::new(1, 0);
    let address = b.allocate_word();
    let value = b.allocate_word();
    b.read_once(address, &[value]);
    let mut x: Vec<_> = (0..64).map(|i| value.bits().bit(i)).collect();
    for _ in 0..rounds {
        x = (0..64)
            .map(|i| {
                let other = x[(i + 7) % 64].clone().xor(x[(i + 13) % 64].clone());
                b.product(x[i].clone(), other).xor(x[(i + 1) % 64].clone())
            })
            .collect();
    }
    let mut compiled = b.finish();
    // Instances are matched by their read-once cell alone.
    compiled.component.right.remove(0);
    (compiled, address, value)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (mut log_count, mut rounds, mut repeats, mut threads) = (14usize, 32usize, 3usize, 1usize);
    let mut backend = String::from("rmfe16");
    let mut trace = false;
    let mut args = std::env::args().skip(1);
    while let Some(key) = args.next() {
        match key.as_str() {
            "--log-count" => log_count = args.next().ok_or("log count")?.parse()?,
            "--rounds" => rounds = args.next().ok_or("rounds")?.parse()?,
            "--repeats" => repeats = args.next().ok_or("repeats")?.parse()?,
            "--threads" => threads = args.next().ok_or("threads")?.parse()?,
            "--backend" => backend = args.next().ok_or("backend")?,
            "--profile" => trace = true,
            _ => return Err(format!("unknown option {key}").into()),
        }
    }
    parallel::set_num_threads(threads);
    parallel::init();
    if backend == "flock" && std::env::var_os("RAYON_NUM_THREADS").is_none() {
        unsafe { std::env::set_var("RAYON_NUM_THREADS", threads.to_string()) };
    }
    let boolean = match backend.as_str() {
        "flock" => BooleanBackend::Ordinary,
        "ordinary" => BooleanBackend::Ordinary,
        "rmfe16" => BooleanBackend::Rmfe16,
        "rs64" => BooleanBackend::Rs64,
        _ => return Err(format!("unknown backend {backend}").into()),
    };
    let count = 1usize << log_count;
    let entry = ComponentBuilder::new(0, 0).finish();
    let (worker, address, value) = mixer(rounds);
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![entry.component.clone(), worker.component.clone()],
    };
    let key = Verifier::new(rcs::verifier::Program::from_rcs(
        &program,
        Profile {
            boolean,
            ..Default::default()
        },
    )?)?;
    let cell = |i: usize| (i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let statement = Statement {
        counts: vec![1, count as u32],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: (0..count).map(|i| vec![cell(i)]).collect(),
        log_inv_rate: 1,
    };
    let mut root = entry.witness.allocate(&[]);
    entry.witness.complete(&mut root);
    let frames = vec![
        vec![root],
        (0..count)
            .map(|i| {
                let mut words = worker.witness.allocate(&[]);
                words[address.0 as usize] = i as u64;
                words[value.0 as usize] = cell(i);
                worker.witness.complete(&mut words);
                words
            })
            .collect(),
    ];
    #[cfg(feature = "flock")]
    if backend == "flock" {
        let key = rcs::flock::Flock::new(&program)?;
        let mut samples = Vec::new();
        let (mut verify_ms, mut bytes) = (0., 0);
        for run in 0..=repeats {
            let start = Instant::now();
            let proof = key.prove(&statement, &frames, vec![])?;
            let prove_ms = start.elapsed().as_secs_f64() * 1000.;
            if run == 0 {
                let start = Instant::now();
                key.verify(&statement, &proof)?;
                verify_ms = start.elapsed().as_secs_f64() * 1000.;
                bytes = proof.size();
            } else {
                samples.push(prove_ms);
            }
        }
        samples.sort_by(f64::total_cmp);
        println!(
            "{}",
            json!({
                "backend": backend, "instances": count, "and_gates": 64 * rounds, "threads": threads,
                "prove_ms": samples[samples.len() / 2], "verify_ms": verify_ms, "proof_bytes": bytes, "profile": {}
            })
        );
        return Ok(());
    }
    let (header, words) = pack_frames(key.program(), &frames, vec![])?;
    let profile = profile::Profile::default();
    let mut samples = Vec::new();
    let mut verify_ms = 0.;
    let mut bytes = 0;
    for run in 0..=repeats {
        let _guard =
            (trace && run == repeats).then(|| tracing::subscriber::set_default(profile.clone()));
        let start = Instant::now();
        let proof = key.prove(&statement, &header, &words)?;
        let prove_ms = start.elapsed().as_secs_f64() * 1000.;
        if run == 0 {
            let start = Instant::now();
            key.verify(&statement, &header, &proof)?;
            verify_ms = start.elapsed().as_secs_f64() * 1000.;
            bytes = proof.to_bytes().len();
        } else {
            samples.push(prove_ms);
        }
    }
    samples.sort_by(f64::total_cmp);
    println!(
        "{}",
        json!({
            "backend": backend, "instances": count, "and_gates": 64 * rounds, "threads": threads,
            "witness_words": words.len(), "prove_ms": samples[samples.len() / 2],
            "verify_ms": verify_ms, "proof_bytes": bytes, "profile": profile.report()
        })
    );
    Ok(())
}
