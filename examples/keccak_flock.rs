//! Restored upstream compact single/three-wide Keccak-f proof benchmark.
//! All fixtures are proved and verified; no best-of selection or insecure FS.
#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;
use flock_core::challenger::FsChallenger;
use flock_prover::r1cs_hashes::{keccak, keccak3};
use serde_json::json;
use std::time::Instant;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (mut count, mut threads, mut fixtures, mut repeats, mut offset) =
        (186usize, 1usize, 16usize, 3usize, 1600usize);
    let mut packing = String::from("single");
    let mut args = std::env::args().skip(1);
    while let Some(key) = args.next() {
        let value = args.next().ok_or("missing option value")?;
        match key.as_str() {
            "--count" => count = value.parse()?,
            "--threads" => threads = value.parse()?,
            "--fixtures" => fixtures = value.parse()?,
            "--repeats" => repeats = value.parse()?,
            "--fixture-offset" => offset = value.parse()?,
            "--packing" => packing = value,
            _ => return Err(format!("unknown option {key}").into()),
        }
    }
    assert!(count > 0 && threads > 0 && repeats > 0 && fixtures > 0);
    assert!(matches!(packing.as_str(), "single" | "triple"));
    rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build_global()?;
    assert!(flock_parallel::init_all_core_pool(threads));
    flock_core::lincheck::LC_PCORES_ONLY.store(true, std::sync::atomic::Ordering::Relaxed);
    let start = Instant::now();
    let single = (packing == "single").then(|| keccak::KeccakSetup::new(count));
    let triple = (packing == "triple").then(|| keccak3::KeccakSetup::new(count));
    let setup_ms = start.elapsed().as_secs_f64() * 1000.;
    let mut results = Vec::new();
    for fixture in offset..offset + fixtures {
        let mut rng = (fixture as u64).wrapping_add(0xc0ffee123456789);
        let mut fixture_bytes = Vec::new();
        let states = (0..count)
            .map(|_| {
                let lanes = std::array::from_fn(|_| {
                    rng = rng.wrapping_add(0x9e3779b97f4a7c15);
                    let mut z = rng;
                    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
                    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
                    let word = z ^ (z >> 31);
                    fixture_bytes.extend(word.to_le_bytes());
                    word
                });
                keccak::lanes_to_state(&lanes)
            })
            .collect::<Vec<_>>();
        let mut expected = None;
        let mut samples = Vec::new();
        let mut proof_bytes = 0;
        let mut proof_hash = [0u8; 32];
        for run in 0..=repeats {
            let mut ch = FsChallenger::new(b"zoltraak-restored-flock-keccak-bench-v1");
            let start = Instant::now();
            let (proof, commitment, claim) = match (&single, &triple) {
                (Some(s), _) => s.prove_fast(&states, &mut ch),
                (_, Some(s)) => s.prove_fast(&states, &mut ch),
                _ => unreachable!(),
            };
            let prove_ms = start.elapsed().as_secs_f64() * 1000.;
            let bytes = bincode::serialize(&(&commitment, &proof))?;
            if let Some(expected) = &expected {
                assert_eq!(expected, &bytes, "non-deterministic proof");
            } else {
                expected = Some(bytes.clone());
            }
            let mut ch = FsChallenger::new(b"zoltraak-restored-flock-keccak-bench-v1");
            let start = Instant::now();
            let verified = match (&single, &triple) {
                (Some(s), _) => s.verify(&commitment, &proof, &mut ch),
                (_, Some(s)) => s.verify(&commitment, &proof, &mut ch),
                _ => unreachable!(),
            }
            .map_err(|e| format!("proof rejected: {e:?}"))?;
            assert_eq!(claim, verified);
            let verify_ms = start.elapsed().as_secs_f64() * 1000.;
            proof_bytes = bytes.len();
            proof_hash = keccak256::hash(&bytes);
            if run > 0 {
                samples.push(json!({"prove_ms":prove_ms,"verify_ms":verify_ms}));
            }
        }
        results.push(json!({"fixture":fixture,"fixture_hash":keccak256::hash(&fixture_bytes),"verified":true,"proof_bytes":proof_bytes,"proof_hash":proof_hash,"samples":samples}));
    }
    println!(
        "{}",
        json!({"backend":"restored-flock-keccak","packing":packing,"count":count,"threads":threads,"fixtures":fixtures,"repeats":repeats,"setup_ms":setup_ms,"results":results,"allocator":"LeanVM Jemalloc","pcs":"Ligerito Fast","log_inv_rate":1,"security_component_target_bits":128,"scope":"Keccak-f permutation table, private input states; excludes XMSS and public IO wiring","source":"parent of upstream removal commit 0f0d632","adapted_to":"d5050a6baaccec3270c0609dd74c9f8d75dd5f24"})
    );
    Ok(())
}
