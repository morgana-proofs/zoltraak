//! The XMSS program on the Flock backend, timed like the tiled prover.
use rcs::flock::Flock;
use rcs::programs::xmss::XmssProgram;
use serde_json::json;
use std::time::Instant;

pub fn run(
    pairs: Vec<(rcs::programs::xmss::Claim, lean_xmss::LeanXmssSignature)>,
    repeats: usize,
    threads: usize,
) -> Result<(), Box<dyn std::error::Error>> {
    let (claims, signatures): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
    let start = Instant::now();
    let model = XmssProgram::new()?;
    let key = Flock::new(&model.program)?;
    let compile_ms = start.elapsed().as_secs_f64() * 1000.;
    let mut samples = Vec::new();
    let mut layout = json!({});
    for run in 0..=repeats {
        let start = Instant::now();
        let (statement, frames) = model.solve_frames(&claims, &signatures)?;
        let solve_ms = start.elapsed().as_secs_f64() * 1000.;
        let start = Instant::now();
        let proof = key.prove(&statement, &frames, vec![])?;
        let prove_ms = start.elapsed().as_secs_f64() * 1000.;
        if run > 0 {
            samples.push(
                json!({"solve_ms":solve_ms,"prove_ms":prove_ms,"total_ms":solve_ms+prove_ms}),
            );
            continue;
        }
        // The first run also builds the gates for this row capacity.
        let start = Instant::now();
        key.verify(&statement, &proof)?;
        layout = json!({
            "component_counts": statement.counts, "keccak_instances": statement.counts.last(),
            "first_prove_ms": prove_ms, "verification_once_ms": start.elapsed().as_secs_f64() * 1000.,
            "proof_bytes": proof.size(), "verified": true
        });
    }
    println!(
        "{}",
        json!({
            "schema":1, "backend":"flock", "count":claims.len(), "threads":threads, "repeats":repeats,
            "compile_once_ms":compile_ms, "log_inv_rate":1,
            "allocator":if cfg!(feature="bench") {"LeanVM Jemalloc"} else {"system"},
            "scope":"XMSS witness generation and Flock circuit proof", "layout":layout, "samples":samples
        })
    );
    Ok(())
}
