//! Full RCS XMSS proofs, using upstream known-answer signatures as private fixtures.
#[cfg(feature = "bench")]
#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

#[path = "support/xmss_fixture.rs"]
mod fixture;
#[cfg(feature = "flock")]
#[path = "support/xmss_flock.rs"]
mod flock;
#[cfg(feature = "leanvm-comparison")]
#[path = "support/xmss_leanvm.rs"]
mod leanvm;
#[path = "support/profile.rs"]
mod profile;

use rcs::programs::xmss::XmssProgram;
use serde_json::json;
use std::time::Instant;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (mut count, mut repeats, mut threads) = (1usize, 3usize, 1usize);
    let mut fixture_offset = 0usize;
    let (mut trace, mut solve_only, mut known_answers) = (false, false, false);
    let mut backend = String::from("rcs");
    let mut args = std::env::args().skip(1);
    while let Some(key) = args.next() {
        match key.as_str() {
            "--count" => count = args.next().ok_or("count")?.parse()?,
            "--repeats" => repeats = args.next().ok_or("repeats")?.parse()?,
            "--threads" => threads = args.next().ok_or("threads")?.parse()?,
            "--fixture-offset" => fixture_offset = args.next().ok_or("fixture offset")?.parse()?,
            "--profile" => trace = true,
            "--solve-only" => solve_only = true,
            "--known-answers" => known_answers = true,
            "--backend" => backend = args.next().ok_or("backend")?,
            _ => return Err(format!("unknown option {key}").into()),
        }
    }
    assert!(repeats > 0 && threads > 0);
    if backend == "flock" && std::env::var_os("RAYON_NUM_THREADS").is_none() {
        // Flock runs on rayon's global pool, sized on first use.
        unsafe { std::env::set_var("RAYON_NUM_THREADS", threads.to_string()) };
    }
    parallel::set_num_threads(threads);
    parallel::init();
    assert_eq!(parallel::num_threads(), threads);
    if backend == "leanvm" {
        assert!(
            !known_answers,
            "known-answer mode is reserved for RCS proof-regression checks"
        );
        #[cfg(feature = "leanvm-comparison")]
        return leanvm::run(count, repeats, threads, trace, fixture_offset);
        #[cfg(not(feature = "leanvm-comparison"))]
        return Err("build with --features leanvm-comparison".into());
    }
    if backend != "rcs" && backend != "flock" {
        return Err(format!("unknown backend {backend}").into());
    }
    let pairs = if known_answers {
        assert!(count <= 3);
        assert_eq!(fixture_offset, 0);
        [
            "verify_valid_known_answer",
            "verify_valid_second_tree",
            "verify_valid_last_leaf",
        ]
        .into_iter()
        .take(count)
        .map(fixture::fixture)
        .collect()
    } else {
        fixture::batch_from(fixture_offset, count)
    };
    if backend == "flock" {
        #[cfg(feature = "flock")]
        return flock::run(pairs, repeats, threads);
        #[cfg(not(feature = "flock"))]
        return Err("build with --features flock".into());
    }
    let (claims, signatures): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
    let mut fixture_bytes = Vec::new();
    for (claim, signature) in claims.iter().zip(&signatures) {
        fixture_bytes.extend(claim.public_key);
        fixture_bytes.extend(claim.message);
        fixture_bytes.extend(signature.to_bytes());
    }
    let fixture_hash = keccak256::hash(&fixture_bytes);
    let start = Instant::now();
    let model = XmssProgram::new()?;
    let compile_ms = start.elapsed().as_secs_f64() * 1000.;
    let profile = profile::Profile::default();
    let mut samples = Vec::new();
    let mut layout = json!({});
    let mut verified_bytes = None;
    for run in 0..=repeats {
        let _guard = (trace && (solve_only || run == repeats))
            .then(|| tracing::subscriber::set_default(profile.clone()));
        let start = Instant::now();
        let (statement, header, words) = model.solve(&claims, &signatures)?;
        let solve_ms = start.elapsed().as_secs_f64() * 1000.;
        if run == 0 {
            layout = json!({
                "words": words.len(), "stack_log": usize::from(header.word_bits).max(leanvm_verifier::MIN_STACKED_LOG),
                "tiles": header.tiles.len(), "keccak_instances": statement.counts.last(),
                "component_counts": statement.counts, "solve_ms": solve_ms
            });
        }
        if solve_only {
            break;
        }
        let start = Instant::now();
        let proof = model.verifier.prove_owned(&statement, &header, words)?;
        let prove_ms = start.elapsed().as_secs_f64() * 1000.;
        let bytes = proof.to_bytes();
        if let Some(expected) = &verified_bytes {
            assert_eq!(
                expected, &bytes,
                "repeated proof differs from verified warmup"
            );
            samples.push(
                json!({"solve_ms":solve_ms,"prove_ms":prove_ms,"total_ms":solve_ms+prove_ms}),
            );
        } else {
            let start = Instant::now();
            model.verifier.verify(&statement, &header, &proof)?;
            layout["verification_once_ms"] = json!(start.elapsed().as_secs_f64() * 1000.);
            layout["proof_bytes"] = json!(bytes.len());
            layout["proof_hash"] = json!(keccak256::hash(&bytes));
            layout["verified"] = json!(true);
            verified_bytes = Some(bytes);
        }
    }
    println!(
        "{}",
        json!({
            "schema":1, "backend":backend, "fixture_hash":fixture_hash, "fixture_offset":fixture_offset,
            "protocol_version":rcs::PROTOCOL_VERSION, "program_domain":model.verifier.program_id().0,
            "security_bits":leanvm_verifier::SECURITY_BITS, "log_inv_rate":1, "count":count,
            "threads":threads, "repeats":repeats, "compile_once_ms":compile_ms,
            "allocator":if cfg!(feature="bench") {"LeanVM Jemalloc"} else {"system"},
            "scope":"XMSS witness generation and tiled proof", "layout":layout,"samples":samples,"profile":profile.report()
        })
    );
    Ok(())
}
