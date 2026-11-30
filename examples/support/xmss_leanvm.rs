use super::{fixture, profile};
use lean_xmss::LeanXmssPublicKey;
use leanvm_aggregation::{OutputClaims, aggregate};
use leanvm_experimental_core::ExperimentalProver;
use serde_json::json;
use std::time::Instant;

pub fn run(
    count: usize,
    repeats: usize,
    threads: usize,
    trace: bool,
    fixture_offset: usize,
) -> Result<(), Box<dyn std::error::Error>> {
    assert!(count > 0);
    let raw = fixture::batch_from(fixture_offset, count)
        .into_iter()
        .map(|(claim, sig)| {
            (
                LeanXmssPublicKey::from_bytes(&claim.public_key),
                claim.message,
                sig,
            )
        })
        .collect::<Vec<_>>();
    let mut fixture_bytes = Vec::new();
    for (pk, message, signature) in &raw {
        fixture_bytes.extend(pk.to_bytes());
        fixture_bytes.extend(message);
        fixture_bytes.extend(signature.to_bytes());
    }
    let fixture_hash = keccak256::hash(&fixture_bytes);
    let mut expected = raw
        .iter()
        .map(|(pk, message, _)| (*pk, *message))
        .collect::<Vec<_>>();
    expected.sort();
    let started = Instant::now();
    let program = leanvm_aggregation::unified_guest();
    let compile_ms = started.elapsed().as_secs_f64() * 1000.;
    let profile = profile::Profile::default();
    let mut samples = Vec::new();
    let mut metadata = json!(null);
    let mut expected_bytes = None;
    let mut verification_once_ms = None;
    for run in 0..=repeats {
        let _guard =
            (trace && run == repeats).then(|| tracing::subscriber::set_default(profile.clone()));
        let started = Instant::now();
        let (claims, proof, stats) = aggregate::<ExperimentalProver>(
            &[],
            raw.clone(),
            Vec::new(),
            None,
            OutputClaims::All,
            1,
        )?;
        let prove_ms = started.elapsed().as_secs_f64() * 1000.;
        assert_eq!(
            claims.lean_xmss, expected,
            "all distinct input claims must be proved"
        );
        let bytes = proof.to_bytes();
        let verify_ms = if let Some(expected) = &expected_bytes {
            assert_eq!(
                expected, &bytes,
                "every repetition must equal the verified proof"
            );
            None
        } else {
            let started = Instant::now();
            assert!(proof.verify(&claims));
            let ms = started.elapsed().as_secs_f64() * 1000.;
            expected_bytes = Some(bytes.clone());
            Some(ms)
        };
        if let Some(ms) = verify_ms {
            verification_once_ms = Some(ms);
        }
        let hash = keccak256::hash(&bytes);
        metadata = json!({"cycles":stats.cycles,"table_heights":stats.table_heights,"committed_words":stats.total_committed,"memory_used":stats.memory_used,"proof_bytes":bytes.len(),"proof_hash":hash,"verified":true});
        if run > 0 {
            samples.push(json!({"total_ms":prove_ms,"verify_ms":verify_ms}));
        }
    }
    println!(
        "{}",
        serde_json::to_string(
            &json!({"schema":1,"backend":"leanvm","fixture_hash":fixture_hash,"fixture_offset":fixture_offset,"protocol_version":leanvm_aggregation::PROTOCOL_VERSION,"security_bits":leanvm_verifier::SECURITY_BITS,"log_inv_rate":1,"verification_once_ms":verification_once_ms,"count":count,"threads":threads,"repeats":repeats,"allocator":"LeanVM Jemalloc","compile_once_ms":compile_ms,"guest_instructions":program.prog.len(),"scope":"Full LeanVM signature aggregation, including hints, execution and proof; verification separate; fixture loading and guest compilation excluded","samples":samples,"stats":metadata,"profile":profile.report()})
        )?
    );
    Ok(())
}
