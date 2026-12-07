//! Upstream known-answer vectors, only for examples and tests.
use lean_xmss_legacy::{LeanXmssPublicKey, LeanXmssSignature};
use rcs::programs::xmss_legacy::Claim;

pub fn decode(name: &str) -> Result<(Claim, LeanXmssSignature), String> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/xmss")
        .join(name)
        .join("data.yaml");
    let text = std::fs::read_to_string(path).unwrap();
    let field = |key: &str| {
        let prefix = format!("  {key}: '0x");
        let value = text
            .lines()
            .find_map(|line| line.strip_prefix(&prefix))
            .unwrap()
            .strip_suffix('\'')
            .unwrap();
        (0..value.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&value[i..i + 2], 16).unwrap())
            .collect::<Vec<_>>()
    };
    let claim = Claim {
        public_key: field("public_key")
            .try_into()
            .map_err(|_| String::from("public key length"))?,
        message: field("message")
            .try_into()
            .map_err(|_| String::from("message length"))?,
    };
    let signature = LeanXmssSignature::from_bytes(
        &field("signature")
            .try_into()
            .map_err(|_| String::from("signature length"))?,
    );
    Ok((claim, signature))
}

pub fn fixture(name: &str) -> (Claim, LeanXmssSignature) {
    let (claim, signature) = decode(name).unwrap();
    assert!(lean_xmss_legacy::verify(
        &LeanXmssPublicKey::from_bytes(&claim.public_key),
        &claim.message,
        &signature
    ));
    (claim, signature)
}

/// Distinct valid claims without expensive key generation. Changing the final
/// top sibling defines a new public root; all lower paths and WOTS values stay
/// the known-answer vector. Native verification checks every generated claim.
pub fn batch_from(start: usize, count: usize) -> Vec<(Claim, LeanXmssSignature)> {
    use lean_xmss_legacy::internals as native;
    let names = [
        "verify_valid_known_answer",
        "verify_valid_second_tree",
        "verify_valid_last_leaf",
    ];
    let bases = names.map(|name| {
        let (claim, signature) = fixture(name);
        let pp: [u8; 16] = claim.public_key[16..].try_into().unwrap();
        let e = signature.leaf_index();
        let (_, bottom) = native::layer_root(
            &pp,
            0,
            e,
            &claim.message,
            native::sig_bottom(&signature),
            |_| {},
        )
        .unwrap();
        let mut last = [[0; 16]; 2];
        native::layer_root(
            &pp,
            1,
            e >> 16,
            &bottom,
            native::sig_top(&signature),
            |children| last = *children,
        )
        .unwrap();
        (claim, signature, last)
    });
    let mut unique = std::collections::BTreeSet::new();
    (start..start + count)
        .map(|i| {
            let (base, signature, children) = &bases[i % 3];
            let mut claim = base.clone();
            let mut children = *children;
            let side = ((signature.leaf_index() >> 31) & 1) as usize;
            let mut sibling = [0u8; 16];
            sibling[..8].copy_from_slice(&(i as u64 + 1).to_le_bytes());
            sibling[8..].copy_from_slice(b"RCS-XMSS");
            children[1 - side] = sibling;
            let pp: [u8; 16] = claim.public_key[16..].try_into().unwrap();
            let root = native::th(
                &pp,
                &native::tweak(native::TWEAK_NODE, native::layer_hi(1, 16), 0),
                children.as_flattened(),
            );
            claim.public_key[..16].copy_from_slice(&root);
            let mut bytes = signature.to_bytes();
            let end = bytes.len();
            bytes[end - 16..].copy_from_slice(&sibling);
            let signature = LeanXmssSignature::from_bytes(&bytes);
            assert!(lean_xmss_legacy::verify(
                &LeanXmssPublicKey::from_bytes(&claim.public_key),
                &claim.message,
                &signature
            ));
            assert!(unique.insert((claim.public_key, claim.message)));
            (claim, signature)
        })
        .collect()
}
