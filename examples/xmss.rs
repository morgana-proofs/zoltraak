//! Full RCS XMSS proofs, using upstream known-answer signatures as private fixtures.
#[cfg(feature = "validation")]
#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

#[path = "support/xmss_fixture.rs"]
mod fixture;
#[cfg(feature = "leanvm-comparison")]
#[path = "support/xmss_leanvm.rs"]
mod leanvm;
#[path = "validation/profile.rs"]
mod profile;

use rcs::programs::xmss::{COMPONENT_NAMES, KECCAK_COMPONENTS, XmssProgram};
use serde_json::json;
use std::time::Instant;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (mut count, mut repeats, mut threads) = (1usize, 3usize, 1usize);
    let (mut trace, mut solve_only, mut known_answers) = (false, false, false);
    let mut backend = String::from("rcs");
    let mut args = std::env::args().skip(1);
    while let Some(key) = args.next() {
        match key.as_str() {
            "--count" => count = args.next().ok_or("count")?.parse()?,
            "--repeats" => repeats = args.next().ok_or("repeats")?.parse()?,
            "--threads" => threads = args.next().ok_or("threads")?.parse()?,
            "--profile" => trace = true,
            "--solve-only" => solve_only = true,
            "--known-answers" => known_answers = true,
            "--backend" => backend = args.next().ok_or("backend")?,
            _ => return Err(format!("unknown option {key}").into()),
        }
    }
    assert!(repeats > 0 && threads > 0);
    parallel::set_num_threads(threads);
    parallel::init();
    if backend == "leanvm" {
        assert!(
            !known_answers,
            "known-answer mode is reserved for RCS proof-regression checks"
        );
        #[cfg(feature = "leanvm-comparison")]
        return leanvm::run(count, repeats, threads, trace);
        #[cfg(not(feature = "leanvm-comparison"))]
        return Err("build with --features leanvm-comparison".into());
    }
    assert_eq!(backend, "rcs");
    let pairs = if known_answers {
        assert!(count <= 3);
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
        fixture::batch(count)
    };
    let (claims, signatures): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
    let mut fixture_bytes = Vec::new();
    for (claim, signature) in claims.iter().zip(&signatures) {
        fixture_bytes.extend(claim.public_key);
        fixture_bytes.extend(claim.message);
        fixture_bytes.extend(signature.to_bytes());
    }
    let fixture_hash = keccak256::hash(&fixture_bytes);
    let started = Instant::now();
    let model = XmssProgram::new();
    let compile_ms = started.elapsed().as_secs_f64() * 1000.;
    let profile = profile::Profile::default();
    let (mut samples, mut metadata, mut expected_bytes) = (Vec::new(), json!(null), None);
    let mut verification_once_ms = None;
    for run in 0..=if solve_only { 0 } else { repeats } {
        let _guard =
            (trace && run == repeats).then(|| tracing::subscriber::set_default(profile.clone()));
        let started = Instant::now();
        let (statement, mut execution) = model.solve(&claims, &signatures)?;
        let solve_ms = started.elapsed().as_secs_f64() * 1000.;
        let layout = model.program.layout(&statement)?;
        let opening_run = 512u64 << (layout.y.max(9) - 9).min(3);
        let components=model.program.components.iter().zip(&statement.counts).enumerate().map(|(c,(component,&n))| {
            json!({"id":c,"name":COMPONENT_NAMES[c],"instances":n,"witness_words":component.witness_words,"cells":u64::from(n)*u64::from(component.witness_words),"opening_units":u64::from(component.witness_words)*u64::from(n).div_ceil(opening_run).max(1),"keccak":KECCAK_COMPONENTS.contains(&c),"left_ports":component.left.len(),"right_ports":component.right.len()})
        }).collect::<Vec<_>>();
        let keccak_cells = components
            .iter()
            .filter(|c| c["keccak"].as_bool().unwrap())
            .map(|c| c["cells"].as_u64().unwrap())
            .sum::<u64>();
        let keccak_instances = KECCAK_COMPONENTS.map(|c| statement.counts[c]).sum::<u32>();
        let opening_units = components
            .iter()
            .map(|c| c["opening_units"].as_u64().unwrap())
            .sum::<u64>();
        let keccak_opening_units = components
            .iter()
            .filter(|c| c["keccak"].as_bool().unwrap())
            .map(|c| c["opening_units"].as_u64().unwrap())
            .sum::<u64>();
        assert_eq!(keccak_instances as usize, 186 * count);
        metadata = json!({"components":components,"words":layout.words,"stack_log":layout.stack_log,"x":layout.x,"y":layout.y,"z":layout.z,"product_log":layout.operation_vars(),"keccak_instances":keccak_instances,"keccak_cells":keccak_cells,"opening_units":opening_units,"keccak_opening_units":keccak_opening_units,"no_ram":statement.initial_ram.is_empty() && statement.final_ram.is_empty(),"public_words_per_pair":8,"fingerprint_degree":rcs::verifier::product::fingerprint_degree(&model.program,&statement)});
        if solve_only {
            metadata["solve_ms"] = json!(solve_ms);
            break;
        }
        let started = Instant::now();
        let proof = rcs::prover::prove(&model.program, &statement, &mut execution)?;
        let prove_ms = started.elapsed().as_secs_f64() * 1000.;
        let bytes = proof.to_bytes();
        let verify_ms = if let Some(expected) = &expected_bytes {
            assert_eq!(
                expected, &bytes,
                "every repetition must equal the verified proof"
            );
            None
        } else {
            let started = Instant::now();
            rcs::verify(&model.program, &statement, &proof)?;
            let ms = started.elapsed().as_secs_f64() * 1000.;
            expected_bytes = Some(bytes.clone());
            Some(ms)
        };
        let hash = keccak256::hash(&bytes);
        metadata["verified"] = json!(true);
        metadata["proof_bytes"] = json!(bytes.len());
        metadata["proof_hash"] = json!(hash);
        if let Some(ms) = verify_ms {
            verification_once_ms = Some(ms);
        }
        metadata["verification_once_ms"] = json!(verification_once_ms);
        if run > 0 {
            samples.push(json!({"solve_ms":solve_ms,"prove_ms":prove_ms,"verify_ms":verify_ms,"total_ms":solve_ms+prove_ms}));
        }
    }
    let spans = profile.report();
    let ms = |name: &str| {
        spans
            .get(name)
            .and_then(|v| v.get(1))
            .and_then(|v| v.as_f64())
            .unwrap_or(0.)
    };
    let measured = ms("Solve XMSS") + ms("Prove RCS");
    let direct = ms("Keccak evaluation") + ms("Keccak witness") + ms("Keccak IOP");
    let shared = [
        "Flatten witness",
        "Commitment",
        "OOD",
        "Selection",
        "Ring switch",
        "Jagged",
        "PCS opening",
        "Boolean openings",
    ]
    .iter()
    .map(|s| ms(s))
    .sum::<f64>();
    let live_fraction = metadata["keccak_cells"].as_u64().unwrap() as f64
        / metadata["words"].as_u64().unwrap() as f64;
    let padded_fraction = metadata["keccak_cells"].as_u64().unwrap() as f64
        / (1u64 << metadata["stack_log"].as_u64().unwrap()) as f64;
    let opening_fraction = metadata["keccak_opening_units"].as_u64().unwrap() as f64
        / metadata["opening_units"].as_u64().unwrap() as f64;
    let opening_ms = ms("Boolean openings");
    let attributed = direct + (shared - opening_ms) * live_fraction + opening_ms * opening_fraction;
    let conservative = direct
        + (shared - opening_ms) * padded_fraction
        + opening_ms * opening_fraction.min(padded_fraction);
    println!(
        "{}",
        serde_json::to_string(
            &json!({"schema":1,"fixture_hash":fixture_hash,"backend":"rcs","protocol_version":rcs::PROTOCOL_VERSION,"count":count,"threads":threads,"repeats":repeats,"compile_once_ms":compile_ms,"allocator":if cfg!(feature="validation") {"LeanVM Jemalloc"} else {"system"},"scope":"Full RCS proof and witness generation; verification separate; compilation and fixture loading excluded", "layout":metadata,"samples":samples,"profile":spans,"attribution":trace.then(||json!({"measured_ms":measured,"keccak_direct_ms":direct,"shared_cell_protocols_ms":shared,"keccak_live_cell_fraction":live_fraction,"keccak_padded_cell_fraction":padded_fraction,"keccak_associated_fraction_live":(direct+shared*live_fraction)/measured,"keccak_associated_fraction_padded":(direct+shared*padded_fraction)/measured,"keccak_opening_work_fraction":opening_fraction,"keccak_associated_fraction_work_units":attributed/measured,"keccak_associated_fraction_padded_work_units":conservative/measured,"grand_product_ms":ms("Grand product"),"grand_product_fully_excluded":true,"note":"Cell-proportional attribution is an estimate; common Boolean setup and unclassified work are conservatively excluded. The padded estimate also excludes all zero commitment padding."}))})
        )?
    );
    Ok(())
}
