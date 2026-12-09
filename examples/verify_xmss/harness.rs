//! Profile the ordinary verifier repeatedly on one fixed XMSS proof.

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../support/xmss_fixture.rs"]
mod fixture;
#[path = "../support/profile.rs"]
mod profile;

use serde_json::json;
use std::time::Instant;

pub fn run(
    build: impl FnOnce() -> rcs::Result<rcs::programs::xmss_1_layer::XmssProgram>,
    prepare_verifier: impl FnOnce() -> rcs::Result<rcs::Verifier>,
    component_names: &[&str],
) -> Result<(), Box<dyn std::error::Error>> {
    let (mut count, mut repeats, mut fixture_offset) = (8usize, 5usize, 0usize);
    let mut args = std::env::args().skip(1);
    while let Some(key) = args.next() {
        let value = args.next().ok_or("missing option value")?;
        match key.as_str() {
            "--count" => count = value.parse()?,
            "--repeats" => repeats = value.parse()?,
            "--fixture-offset" => fixture_offset = value.parse()?,
            _ => return Err(format!("unknown option {key}").into()),
        }
    }
    assert!(count > 0 && repeats > 0);
    parallel::set_num_threads(1);
    parallel::init();
    let (claims, signatures): (Vec<_>, Vec<_>) = fixture::batch_from(fixture_offset, count)
        .into_iter()
        .unzip();
    let model = build()?;
    let (statement, header, words) = model.solve(&claims, &signatures)?;
    let committed_words = words.len();
    let proof = model.verifier.prove_owned(&statement, &header, words)?;
    let started = Instant::now();
    let verifier = prepare_verifier()?;
    let prepare_verifier_ms = started.elapsed().as_secs_f64() * 1000.;
    let bytes = &proof;
    let hash = keccak256::hash(&bytes);

    // Warm both modes, including tracing callsite registration, outside samples.
    verifier.verify(&statement, &header, &proof).then_some(()).ok_or("execution proof rejected")?;
    {
        let _guard = tracing::subscriber::set_default(profile::Profile::default());
        verifier.verify(&statement, &header, &proof).then_some(()).ok_or("execution proof rejected")?;
    }
    let (mut unprofiled, mut profiled) = (Vec::new(), Vec::new());
    for run in 0..repeats {
        for traced in if run % 2 == 0 {
            [false, true]
        } else {
            [true, false]
        } {
            let spans = profile::Profile::default();
            let guard = traced.then(|| tracing::subscriber::set_default(spans.clone()));
            let started = Instant::now();
            verifier.verify(&statement, &header, &proof).then_some(()).ok_or("execution proof rejected")?;
            let wall_ms = started.elapsed().as_secs_f64() * 1000.;
            drop(guard);
            if traced {
                profiled.push(json!({"wall_ms":wall_ms,"spans":spans.report()}));
            } else {
                unprofiled.push(wall_ms);
            }
        }
    }
    let components: Vec<_> = component_names
        .iter()
        .zip(&statement.counts)
        .map(|(name, count)| json!({"name":name,"instances":count}))
        .collect();
    println!(
        "{}",
        serde_json::to_string(&json!({
            "schema":1,"protocol_version":rcs::PROTOCOL_VERSION,"count":count,
            "fixture_offset":fixture_offset,"repeats":repeats,"verification_threads":1,
            "clock":"std::time::Instant","allocator":"LeanVM Jemalloc",
            "scope":"Repeated verification of one fixed XMSS proof with a prepared program key",
            "prepare_verifier_ms":prepare_verifier_ms,"program_validation":"once-before-verification",
            "program_domain":verifier.program_id().0,
            "security_bits":leanvm_verifier::SECURITY_BITS,"log_inv_rate":statement.log_inv_rate,
            "proof_bytes":bytes.len(),"proof_hash":hash,"verified":true,
            "layout":{"words":committed_words,"stack_log":usize::from(header.word_bits).max(leanvm_verifier::MIN_STACKED_LOG),
                "tiles":header.tiles.len(),"instance_bits":header.instance_bits},
            "components":components,"unprofiled_ms":unprofiled,"profiled":profiled
        }))?
    );
    Ok(())
}
