//! Full RCS XMSS proofs, using upstream known-answer signatures as private fixtures.
#[cfg(feature = "bench")]
#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

#[path = "support/xmss_fixture.rs"]
mod fixture;
#[cfg(feature = "leanvm-comparison")]
#[path = "support/xmss_leanvm.rs"]
mod leanvm;
#[path = "support/profile.rs"]
mod profile;

#[cfg(feature = "flock-comparison")]
#[path = "support/xmss_flock/mod.rs"]
mod flock;

use rcs::programs::xmss::{COMPONENT_NAMES, KECCAK_COMPONENTS, XmssProgram};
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
    parallel::set_num_threads(threads);
    parallel::init();
    assert_eq!(parallel::num_threads(), threads);
    if backend == "flock" {
        assert!(!known_answers && !solve_only);
        #[cfg(feature = "flock-comparison")]
        return flock::run(count, repeats, threads, trace, fixture_offset);
        #[cfg(not(feature = "flock-comparison"))]
        return Err("build with --features flock-comparison".into());
    }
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
    assert_eq!(backend, "rcs");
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
    assert_eq!(
        model.program.digest()?,
        model.domain(),
        "offline XMSS program domain"
    );
    let verifier = rcs::Verifier::new(&model.program, model.domain())?;
    let compile_ms = started.elapsed().as_secs_f64() * 1000.;
    let profile = profile::Profile::default();
    if trace {
        tracing::subscriber::set_global_default(profile.clone()).expect("profile subscriber");
    }
    let (mut samples, mut metadata, mut expected_bytes) = (Vec::new(), json!(null), None);
    let mut verification_once_ms = None;
    for run in 0..=if solve_only { 0 } else { repeats } {
        let _guard = trace.then(|| tracing::subscriber::set_default(profile.clone()));
        let before = trace.then(|| profile.report());
        let started = Instant::now();
        let (statement, mut execution) = model.solve(&claims, &signatures)?;
        let solve_ms = started.elapsed().as_secs_f64() * 1000.;
        let layout = verifier.layout(&statement)?;
        let components=model.program.components.iter().zip(&statement.counts).enumerate().map(|(c,(component,&n))| {
            let plan=execution.compiled().component(c);
            #[cfg(not(feature = "flock"))]
            assert_eq!(plan.instance_pack()==512,KECCAK_COMPONENTS.contains(&c));
            json!({"id":c,"name":COMPONENT_NAMES[c],"instances":n,"witness_words":component.witness_words,"layer_widths":component.layers.iter().map(|l|l.left.len()).collect::<Vec<_>>(),"nonlinear_positions":component.layers.iter().map(|l|l.left.iter().zip(&l.right).filter(|(a,b)|!a.terms.is_empty()&&!b.terms.is_empty()).count()).sum::<usize>(),"cells":u64::from(n)*u64::from(component.witness_words),"keccak":KECCAK_COMPONENTS.contains(&c),"instance_pack":plan.instance_pack(),"boolean_cache_payload_bytes":plan.cache_payload_bytes(n as usize),"left_ports":component.left.len(),"right_ports":component.right.len()})
        }).collect::<Vec<_>>();
        let keccak_cells = components
            .iter()
            .filter(|c| c["keccak"].as_bool().unwrap())
            .map(|c| c["cells"].as_u64().unwrap())
            .sum::<u64>();
        let keccak_instances = KECCAK_COMPONENTS.map(|c| statement.counts[c]).sum::<u32>();
        assert_eq!(keccak_instances as usize, 186 * count);
        metadata = json!({"components":components,"words":layout.words,"stack_log":layout.stack_log,"x":layout.x,"y":layout.y,"z":layout.z,"product_log":layout.operation_vars(),"keccak_instances":keccak_instances,"keccak_cells":keccak_cells,"no_ram":statement.initial_ram.is_empty() && statement.final_ram.is_empty(),"public_words_per_pair":8,"fingerprint_degree":rcs::verifier::product::fingerprint_degree(&model.program,&statement)});
        metadata["gkr_schedule"] = json!(if layout.gkr.shared_keccak.is_some() {
            "shared-keccak-core"
        } else {
            "adaptive-native-height"
        });
        metadata["gkr_layers"] = json!(
            layout
                .gkr
                .shared_keccak
                .as_ref()
                .map_or(layout.gkr.layers.as_slice(), |p| p.layers.as_slice())
                .iter()
                .enumerate()
                .map(|(i, s)| json!({"index":i,"x":s.x,"y":s.y,"z":s.z,"components":s.components}))
                .collect::<Vec<_>>()
        );
        metadata["gkr_sumcheck_rounds"] = json!(
            layout
                .gkr
                .shared_keccak
                .as_ref()
                .map_or_else(|| layout.gkr.sumcheck_rounds(), |p| p.sumcheck_rounds())
        );
        if solve_only {
            metadata["solve_ms"] = json!(solve_ms);
            break;
        }
        let started = Instant::now();
        let proof = rcs::prover::prove(&model.program, &statement, &mut execution)?;
        let prove_ms = started.elapsed().as_secs_f64() * 1000.;
        metadata["shared_keccak"] = json!(execution.shared_keccak_statistics());
        let bytes = proof.to_bytes();
        let matched = if let Some(expected) = &expected_bytes {
            assert_eq!(
                expected, &bytes,
                "every repetition must equal the verified proof"
            );
            true
        } else {
            expected_bytes = Some(bytes.clone());
            false
        };
        let verify_ms = if !matched || trace {
            let started = Instant::now();
            verifier.verify(&statement, &proof)?;
            let ms = started.elapsed().as_secs_f64() * 1000.;
            Some(ms)
        } else {
            None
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
            let mut sample = json!({"solve_ms":solve_ms,"prove_ms":prove_ms,"verify_ms":verify_ms,"total_ms":solve_ms+prove_ms});
            if let Some(before) = before {
                let after = profile.report();
                let phases = after
                    .as_object()
                    .unwrap()
                    .iter()
                    .map(|(name, v)| {
                        let old = before.get(name).and_then(|v| v[1].as_f64()).unwrap_or(0.);
                        (name.clone(), json!(v[1].as_f64().unwrap() - old))
                    })
                    .collect::<serde_json::Map<_, _>>();
                sample["phases"] = json!(phases);
            }
            samples.push(sample);
        }
    }
    let spans = profile.report();
    println!(
        "{}",
        serde_json::to_string(
            &json!({"schema":1,"fixture_hash":fixture_hash,"fixture_offset":fixture_offset,"backend":"rcs","protocol_version":rcs::PROTOCOL_VERSION,"program_domain":model.domain().0,"security_bits":leanvm_verifier::SECURITY_BITS,"log_inv_rate":1,"count":count,"threads":threads,"repeats":repeats,"compile_once_ms":compile_ms,"allocator":if cfg!(feature="bench") {"LeanVM Jemalloc"} else {"system"},"scope":"Full RCS proof and witness generation; verification separate; compilation and fixture loading excluded", "layout":metadata,"samples":samples,"profile":spans})
        )?
    );
    Ok(())
}
