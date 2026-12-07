//! One-layer upstream vectors and distinct, natively verified smoke-test rows.
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature, internals as native};
use rcs::programs::xmss_1_layer::Claim;

pub fn unhex<const N: usize>(s: &str) -> [u8; N] {
    assert_eq!(s.len(), 2 * N);
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

pub fn known_answer() -> (Claim, LeanXmssSignature) {
    let mut lines = include_str!("../../tests/fixtures/xmss_1_layer/known_answer.hex").lines();
    let claim = Claim {
        public_key: unhex(lines.next().unwrap()),
        message: std::array::from_fn(|i| (7 * i + 3) as u8),
    };
    let sig = LeanXmssSignature::from_bytes(&unhex(lines.next().unwrap()));
    assert!(lean_xmss::verify(
        &LeanXmssPublicKey::from_bytes(&claim.public_key),
        &claim.message,
        &sig
    ));
    (claim, sig)
}

/// For small benchmarks, vary the final sibling of the known-answer signature.
/// The website comparison uses the upstream signers cache for both implementations.
pub fn batch_from(start: usize, count: usize) -> Vec<(Claim, LeanXmssSignature)> {
    let (base, signature) = known_answer();
    let pp = base.public_key[16..].try_into().unwrap();
    let mut index = signature.leaf_index();
    let mut node = native::wots_leaf(
        &pp,
        index,
        &base.message,
        native::sig_randomizer(&signature),
        native::sig_chain_values(&signature),
    )
    .unwrap();
    for (level, sibling) in native::sig_path(&signature)[..31].iter().enumerate() {
        let children = if index & 1 == 0 {
            [node, *sibling]
        } else {
            [*sibling, node]
        };
        index >>= 1;
        node = native::th(
            &pp,
            &native::tweak(native::TWEAK_NODE, level as u32 + 1, index),
            children.as_flattened(),
        );
    }
    (start..start + count)
        .map(|i| {
            let mut sibling = [0; 16];
            sibling[..8].copy_from_slice(&(i as u64).to_le_bytes());
            sibling[8..].copy_from_slice(b"RCS-XMSS");
            let children = if index == 0 {
                [node, sibling]
            } else {
                [sibling, node]
            };
            let root = native::th(
                &pp,
                &native::tweak(native::TWEAK_NODE, 32, 0),
                children.as_flattened(),
            );
            let mut claim = base.clone();
            claim.public_key[..16].copy_from_slice(&root);
            let mut bytes = signature.to_bytes();
            bytes[lean_xmss::SIG_SIZE - 16..].copy_from_slice(&sibling);
            let sig = LeanXmssSignature::from_bytes(&bytes);
            assert!(lean_xmss::verify(
                &LeanXmssPublicKey::from_bytes(&claim.public_key),
                &claim.message,
                &sig
            ));
            (claim, sig)
        })
        .collect()
}
