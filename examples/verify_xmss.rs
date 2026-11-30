//! Profile the ordinary verifier repeatedly on one fixed XMSS proof.

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

#[path = "support/xmss_fixture.rs"]
mod fixture;
#[path = "support/profile.rs"]
mod profile;

use rcs::programs::xmss::{COMPONENT_NAMES, XmssProgram};
use serde_json::json;
use std::time::Instant;

fn main() -> Result<(), Box<dyn std::error::Error>> {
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
    let model = XmssProgram::new();
    let started = Instant::now();
    let verifier = rcs::Verifier::new(&model.program, model.domain())?;
    let prepare_verifier_ms = started.elapsed().as_secs_f64() * 1000.;
    let (statement, mut execution) = model.solve(&claims, &signatures)?;
    let proof = rcs::prover::prove(&model.program, &statement, &mut execution)?;
    let bytes = proof.to_bytes();
    let hash = keccak256::hash(&bytes);

    // Warm both modes, including tracing callsite registration, outside samples.
    verifier.verify(&statement, &proof)?;
    {
        let _guard = tracing::subscriber::set_default(profile::Profile::default());
        verifier.verify(&statement, &proof)?;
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
            verifier.verify(&statement, &proof)?;
            let wall_ms = started.elapsed().as_secs_f64() * 1000.;
            drop(guard);
            if traced {
                profiled.push(json!({"wall_ms":wall_ms,"spans":spans.report()}));
            } else {
                unprofiled.push(wall_ms);
            }
        }
    }
    let layout = verifier.layout(&statement)?;
    let components = model.program.components.iter().enumerate().map(|(c, component)| {
        let final_width = component.layers.last().unwrap().left.len();
        json!({"id":c,"name":COMPONENT_NAMES[c],"instances":statement.counts[c],
            "witness_words":component.witness_words,"declared_layers":component.layers.len(),
            "initial_state_bits":component.initial.len(),
            "initial_matrix_nonzeros":component.initial.iter().map(|r|r.terms.len()).sum::<usize>(),
            "residual_matrix_rows":component.residual.len(),
            "residual_matrix_nonzeros":component.residual.iter().map(|r|r.terms.len()).sum::<usize>(),
            "layer_output_widths":component.layers.iter().map(|l|l.left.len()).collect::<Vec<_>>(),
            "final_state_bits":final_width,"inactive_layers":layout.depth-component.layers.len(),
            "declared_matrix_rows":component.layers.iter().map(|l|3*l.left.len()).sum::<usize>(),
            "declared_matrix_nonzeros":component.layers.iter().flat_map(|l|l.left.iter().chain(&l.right).chain(&l.add)).map(|r|r.terms.len()).sum::<usize>()})
    }).collect::<Vec<_>>();
    println!(
        "{}",
        serde_json::to_string(&json!({
            "schema":1,"protocol_version":rcs::PROTOCOL_VERSION,"count":count,
            "fixture_offset":fixture_offset,"repeats":repeats,"verification_threads":1,
            "clock":"std::time::Instant","allocator":"LeanVM Jemalloc",
            "scope":"One fixed proof, reused Verifier::verify; hardcoded program domain; dynamic layout checks, statement digest and all proof checks included; one-time program validation, proving, compilation, fixture creation and proof decoding excluded",
            "prepare_verifier_ms":prepare_verifier_ms,"program_validation":"once-before-verification",
            "program_domain":model.domain().0,
            "security_bits":leanvm_verifier::SECURITY_BITS,"log_inv_rate":statement.log_inv_rate,
            "proof_bytes":bytes.len(),"proof_hash":hash,"verified":true,
            "layout":{"x":layout.x,"y":layout.y,"z":layout.z,"depth":layout.depth,"words":layout.words,"stack_log":layout.stack_log,
                "witness_layout":"dyadic-instance-blocks", "jagged_blocks":statement.counts.iter().map(|n|n.count_ones()).sum::<u32>(),
                "gkr_schedule":if execution.shared_keccak_statistics().is_some() {"shared-keccak-core"} else {"adaptive-native-height"},
                "shared_keccak":execution.shared_keccak_statistics(),
                "gkr_sumcheck_rounds":layout.gkr.shared_keccak.as_ref().map_or_else(||layout.gkr.sumcheck_rounds(),|p|p.sumcheck_rounds()),
                "gkr_layers":layout.gkr.shared_keccak.as_ref().map_or(layout.gkr.layers.as_slice(),|p|p.layers.as_slice()).iter().enumerate().map(|(i,s)|json!({"index":i,"x":s.x,"y":s.y,"z":s.z,"components":s.components})).collect::<Vec<_>>(),
                "gkr_outputs":layout.gkr.outputs.iter().enumerate().filter_map(|(h,s)|s.as_ref().map(|s|json!({"height":h,"x":s.x,"z":s.z,"components":s.components}))).collect::<Vec<_>>()},
            "wire_equality":"factored-bit-lane",
            "witness_coefficients":"prepared-sparse-columns-and-packed-words",
            "components":components,"unprofiled_ms":unprofiled,"profiled":profiled
        }))?
    );
    Ok(())
}
