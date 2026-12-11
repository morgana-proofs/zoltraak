#[allow(dead_code)]
#[path = "../../examples/support/xmss_fixture.rs"]
mod xmss_fixture;
#[allow(dead_code)]
#[path = "../../examples/xmss/program.rs"]
mod xmss_program;
use super::{BooleanBackend, keccak_instance, two_component};
use rcs::{Proof, Statement, Verifier, verifier::Header};
use std::{fs, path::Path};

#[test]
fn extraction_checks_public_shape_and_binds_both_digests() {
    let (v, mut st, mut header, _) = two_component(BooleanBackend::Ordinary);
    let extract =
        |s: &Statement, h: &Header| serde_json::to_value(v.extract(s, h)).unwrap();
    let first = extract(&st, &header);
    assert_eq!(
        first["programId"],
        serde_json::json!(v.program_id().words())
    );
    assert_eq!(first, extract(&st, &header));
    st.public_input[0] ^= 1;
    assert_ne!(first["publicDigest"], extract(&st, &header)["publicDigest"]);
    header.instance_bits = 0;
    assert!(std::panic::catch_unwind(|| v.extract(&st, &header)).is_err());
}

// This fixture producer runs only when the cross-language test requests it.
// Native verification must give the expected decision before a case is exported.
fn write_case(
    dir: &Path,
    key: &Verifier,
    st: &Statement,
    h: &Header,
    proofs: &[(&str, bool, Proof)],
) {
    fs::create_dir(dir).unwrap();
    fs::write(
        dir.join("program.json"),
        serde_json::to_vec(key.program()).unwrap(),
    )
    .unwrap();
    fs::write(dir.join("statement.json"), serde_json::to_vec(st).unwrap()).unwrap();
    fs::write(dir.join("header.json"), serde_json::to_vec(h).unwrap()).unwrap();
    for (label, expected, proof) in proofs {
        assert_eq!(key.verify(st, h, proof), *expected, "{label}");
        let decision = if *expected { "accept" } else { "reject" };
        fs::write(dir.join(format!("{decision}-{label}.bin")), proof).unwrap();
    }
}

fn write_fold_cases(dir: &Path, key: &Verifier, st: &Statement, header: &Header, proof: &Proof) {
    use rcs::verifier::FoldChild;

    let scalars = |values: &[rcs::E]| {
        values
            .iter()
            .flat_map(|v| [v.c0, v.c1])
            .flat_map(u64::to_le_bytes)
            .collect::<Vec<_>>()
    };
    let fresh = key
        .child_obligations(st, header, proof)
        .continue_value()
        .unwrap();
    let advice: Vec<_> = fresh.keccak.iter().map(|q| q.value).collect();
    fs::write(dir.join("fold-advice"), scalars(&advice)).unwrap();
    let child = FoldChild {
        inherited: key.empty_matrix_pair(),
        fresh,
    };
    let mut children = [child.clone(), child];
    for i in 0..2 {
        let proof = key.prove_child_fold(&children).unwrap();
        let pair = key
            .fold_children(&children, &proof)
            .continue_value()
            .unwrap();
        assert!(key.decide_pair(&pair));
        let fields = [
            &pair.tensor.point[..],
            &[pair.tensor.value],
            &pair.keccak_point,
            &[pair.keccak_value],
        ]
        .concat();
        fs::write(dir.join(format!("fold-proof-{i}")), proof).unwrap();
        fs::write(dir.join(format!("fold-result-{i}")), scalars(&fields)).unwrap();
        children[0].inherited = pair;
    }
}

#[test]
#[ignore = "fixture producer for scripts/check_verifier_extraction.py"]
fn export_cross_language_cases() {
    let dir = std::env::var_os("RCS_EXTRACTION_CASES").unwrap();
    let dir = Path::new(&dir);
    // A constant affine component uses no tiles or witness words. An untouched
    // zero RAM cell balances at timestamp zero, including the implicit final value.
    let (v, mut st, mut header) = super::affine_only();
    st.initial_ram = vec![vec![]];
    header.final_times = vec![0];
    let proof = v.prove(&st, &header, &[]).unwrap();
    write_case(
        &dir.join("empty-tiling"),
        &v,
        &st,
        &header,
        &[("empty-table", true, proof)],
    );
    // The one-layer known-answer program exercises read-once memory and the
    // joint Keccak, native and Boolean schedule in a production verifier key.
    let xmss = xmss_program::program().unwrap();
    let (claim, signature) = xmss_fixture::known_answer();
    let (st, h, words) = xmss.solve(&[claim], &[signature]).unwrap();
    let proof = xmss.verifier.prove_owned(&st, &h, words).unwrap();
    write_case(
        &dir.join("xmss"),
        &xmss.verifier,
        &st,
        &h,
        &[("known-answer", true, proof)],
    );
    if std::env::var_os("RCS_STANDALONE_FOLD_CASES").is_some() {
        let case = dir.join("xmss");
        let proof = fs::read(case.join("accept-known-answer.bin")).unwrap();
        write_fold_cases(&case, &xmss.verifier, &st, &h, &proof);
    }
    for (name, backend) in [
        ("ordinary", BooleanBackend::Ordinary),
        ("rmfe", BooleanBackend::Rmfe16),
    ] {
        let (v, mut st, h, words) = two_component(backend);
        let valid = v.prove(&st, &h, &words).unwrap();
        let mut proofs = vec![("mixed", true, valid.clone())];
        for (label, index) in [("root", 0), ("opening", valid.len() - 2)] {
            let mut bad = valid.clone();
            bad[index] ^= 1;
            proofs.push((label, false, bad));
        }
        // Keep the lane suffix valid when changing the byte count.
        let mut extra = valid.clone();
        extra.insert(extra.len() - 1, 0);
        proofs.push(("extra", false, extra));
        let mut truncated = valid.clone();
        truncated.remove(truncated.len() - 2);
        proofs.push(("truncated", false, truncated));
        for (label, lanes) in [("zero-lanes", 0), ("too-many-lanes", 65)] {
            let mut bad = valid.clone();
            *bad.last_mut().unwrap() = lanes;
            proofs.push((label, false, bad));
        }
        proofs.push(("empty", false, vec![]));
        write_case(&dir.join(name), &v, &st, &h, &proofs);

        if name == "ordinary" {
            let mut wide = h.clone();
            wide.word_bits = 16;
            let mut padded = words.clone();
            padded.resize(1 << wide.word_bits, 0);
            let compact = v.prove(&st, &wide, &words).unwrap();
            let full = v.prove(&st, &wide, &padded).unwrap();
            assert_eq!((compact.last(), full.last()), (Some(&1), Some(&64)));
            assert_eq!(&compact[..32], &full[..32]);
            write_case(
                &dir.join("padding"),
                &v,
                &st,
                &wide,
                &[("compact", true, compact), ("expanded", true, full)],
            );
            st.public_input[0] ^= 1;
            let wrong = v.prove(&st, &h, &words).unwrap();
            write_case(
                &dir.join("public-input"),
                &v,
                &st,
                &h,
                &[
                    ("other-statement", false, valid),
                    ("wrong-witness", false, wrong),
                ],
            );
        }
        let (v, st, h, words) = keccak_instance(backend, false);
        let valid = v.prove(&st, &h, &words).unwrap();
        write_case(
            &dir.join(format!("keccak-{name}")),
            &v,
            &st,
            &h,
            &[("permutation", true, valid)],
        );
    }
    let (v, st, h, words) = keccak_instance(BooleanBackend::Rmfe16, true);
    let bad = v.prove(&st, &h, &words).unwrap();
    write_case(
        &dir.join("wrong-keccak"),
        &v,
        &st,
        &h,
        &[("wrong-output", false, bad)],
    );
}
