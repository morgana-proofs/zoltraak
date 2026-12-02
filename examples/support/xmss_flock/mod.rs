pub mod circuit;
mod hash;
mod reference;
use flock_prover::leanxmss::gadgets;

use super::fixture;
use circuit::{Statement, XmssCircuit};
use reference::{PublicKey, Signature};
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
    assert!(
        !trace,
        "pure Flock timing currently has no tracing subscriber"
    );
    // Flock uses Rayon, while LeanVM/RCS use their own worker pool. Restrict
    // Rayon's dispatcher + workers to the same requested total thread count.
    assert!(
        flock_parallel::init_all_core_pool(threads),
        "Flock all-core pool already initialized"
    );
    flock_core::lincheck::LC_PCORES_ONLY.store(true, std::sync::atomic::Ordering::Relaxed);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()?;
    let pairs = fixture::batch_from(fixture_offset, count);
    let mut fixture_bytes = Vec::new();
    let mut statements = Vec::new();
    let mut signatures = Vec::new();
    for (claim, signature) in pairs {
        let bytes = signature.to_bytes();
        fixture_bytes.extend(claim.public_key);
        fixture_bytes.extend(claim.message);
        fixture_bytes.extend(&bytes);
        let st = Statement {
            pk: PublicKey::from_bytes(&claim.public_key),
            msg: claim.message,
        };
        let sig = Signature::from_bytes(&bytes).ok_or("invalid signature encoding")?;
        reference::verify(reference::XmssHash::Keccak, &st.pk, &st.msg, &sig, None)
            .map_err(|e| format!("Keccak reference verifier: {e:?}"))?;
        statements.push(st);
        signatures.push(sig);
    }
    let fixture_hash = keccak256::hash(&fixture_bytes);
    let start = Instant::now();
    let circuit = pool.install(|| XmssCircuit::new(count));
    let compile_ms = start.elapsed().as_secs_f64() * 1000.;
    assert_eq!(circuit.permutations(), 186 * count);
    let mut samples = Vec::new();
    let mut expected = None;
    let mut verification_once_ms = None;
    let mut stats = json!(null);
    for run in 0..=repeats {
        let start = Instant::now();
        let witness = pool.install(|| circuit.witness(&statements, &signatures));
        let witness_ms = start.elapsed().as_secs_f64() * 1000.;
        let start = Instant::now();
        let circuit_ref = &circuit;
        let proof = pool.install(move || circuit_ref.prove(&witness));
        let prove_ms = start.elapsed().as_secs_f64() * 1000.;
        let bytes = bincode::serialize(&(&proof.commitment, &proof.proof))?;
        if let Some(verified) = &expected {
            assert_eq!(verified, &bytes, "timed proof differs from verified warmup");
        } else {
            // Verification runs outside the multithread proving pool.
            let verifier_pool = rayon::ThreadPoolBuilder::new().num_threads(1).build()?;
            let start = Instant::now();
            verifier_pool
                .install(|| circuit.verify(&statements, &proof))
                .map_err(|e| format!("Flock verification: {e:?}"))?;
            verification_once_ms = Some(start.elapsed().as_secs_f64() * 1000.);
            expected = Some(bytes.clone());
        }
        stats = json!({"verified":true,"proof_bytes":bytes.len(),"proof_hash":keccak256::hash(&bytes),
            "permutations":circuit.permutations(),"slot_height_log":circuit.nu(),
            "table_counts":circuit.shape().counts});
        if run > 0 {
            samples.push(
                json!({"witness_ms":witness_ms,"prove_ms":prove_ms,"total_ms":witness_ms+prove_ms}),
            );
        }
    }
    println!(
        "{}",
        serde_json::to_string(&json!({"schema":1,"backend":"flock","protocol_version":2,
        "fixture_hash":fixture_hash,"fixture_offset":fixture_offset,"count":count,"threads":threads,"repeats":repeats,
        "allocator":"LeanVM Jemalloc","compile_once_ms":compile_ms,"verification_once_ms":verification_once_ms,
        "security_bits":128,"log_inv_rate":1,"samples":samples,"stats":stats,"profile":[],
        "scope":"Direct Keccak leanXMSS circuit; Flock witness, union checks, wiring, tuple bus and Ligerito PCS; verification separate",
        "flock_revision":"d5050a6baaccec3270c0609dd74c9f8d75dd5f24"}))?
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use flock_core::field::F128;

    #[test]
    fn absorption_walk_matches_native_for_all_rate_boundaries() {
        use flock_core::circuit::builder::GateType;
        for (len, shift, last) in [
            (64, 0, true),
            (80, 0, true),
            (136, 0, false),
            (136, 8, false),
            (8, 8, true),
        ] {
            let hash::Gate::Boolean(g) = hash::absorb(len, shift, last, 3) else {
                unreachable!()
            };
            let input = (0..13 + (shift + len).div_ceil(16))
                .map(|i| F128::new(i as u64 * 73 + 7, i as u64 * 17 + 9))
                .collect::<Vec<_>>();
            let (mut native, mut walked) = (Vec::new(), Vec::new());
            g.eval(&input, &(), &mut native);
            g.eval_walk(&input, &mut walked);
            assert_eq!(native, walked, "{len}/{shift}/{last}");
        }
    }

    #[test]
    fn full_proof_binds_public_key_message_and_private_signature() {
        let (claim, signature) = fixture::batch_from(1200, 1).pop().unwrap();
        let st = Statement {
            pk: PublicKey::from_bytes(&claim.public_key),
            msg: claim.message,
        };
        let sig = Signature::from_bytes(&signature.to_bytes()).unwrap();
        reference::verify(reference::XmssHash::Keccak, &st.pk, &st.msg, &sig, None).unwrap();
        let circuit = XmssCircuit::new(1);
        assert_eq!(circuit::COMPRESSIONS_PER_SIGNATURE, 186);
        let witness = circuit.witness(&[st], &[sig.clone()]);
        assert_eq!(witness.public, circuit.public(&[st]));
        circuit.assert_rows_satisfy(&witness);
        let proof = circuit.prove(&witness);
        circuit.verify(&[st], &proof).unwrap();
        let mut bad = st;
        bad.msg[0] ^= 1;
        assert!(circuit.verify(&[bad], &proof).is_err());
        let mut bad = st;
        bad.pk.root[0] ^= 1;
        assert!(circuit.verify(&[bad], &proof).is_err());
        let mut bad = st;
        bad.pk.pp[0] ^= 1;
        assert!(circuit.verify(&[bad], &proof).is_err());
        assert!(circuit.verify(&[], &proof).is_err());
        let mut bad = sig;
        bad.layers[1].path[0][0] ^= 1;
        assert!(
            reference::verify(reference::XmssHash::Keccak, &st.pk, &st.msg, &bad, None).is_err()
        );
        // Invalid advice is allowed to reach the prover; it cannot produce
        // an accepting proof for the unchanged public root.
        let rejected = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let witness = circuit.witness(&[st], &[bad]);
            circuit.assert_rows_satisfy(&witness);
            let proof = circuit.prove(&witness);
            circuit.verify(&[st], &proof).is_err()
        }));
        assert!(rejected.unwrap_or(true));
    }
}
