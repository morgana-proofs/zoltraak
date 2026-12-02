//! Keccak-256 version of Flock's leanXMSS reference verifier.
//! Adapted from succinctlabs/flock d5050a6 (MIT OR Apache-2.0).
#![allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum XmssHash {
    Keccak,
}
impl XmssHash {
    pub fn hash(self, data: &[u8]) -> [u8; 32] {
        keccak256::hash(data)
    }
}
pub const N: usize = 16;
/// Winternitz chains per one-time key.
pub const V: usize = 58;
/// Bits per digit: chain positions are `0..=3`.
pub const W: usize = 2;
/// The top chain position.
pub const CHAIN_END: usize = 3;
/// The digit sum every codeword has.
pub const TARGET_SUM: usize = 106;
/// Each layer's tree height.
pub const HEIGHT: usize = 16;
/// One layer's signature: `ρ ‖ y_0..y_57 ‖ π_0..π_15`.
pub const LAYER_SIG_LEN: usize = N * (1 + V + HEIGHT);
/// `LE32(idx) ‖ bottom layer ‖ top layer`.
pub const SIG_LEN: usize = 4 + 2 * LAYER_SIG_LEN;
/// `root ‖ P`.
pub const PK_LEN: usize = 2 * N;

/// A 16-byte value.
pub type Value = [u8; N];

/// Address type tags (byte 7, low 5 bits).
pub const TAG_PRF: u8 = 0;
pub const TAG_CHAIN: u8 = 1;
pub const TAG_LEAF: u8 = 2;
pub const TAG_NODE: u8 = 3;
pub const TAG_PARAM: u8 = 5;
pub const TAG_RANDOMIZER: u8 = 7;
pub const TAG_MSG: u8 = 12;
/// Mock keys only: never hashed by verification.
pub const TAG_FILLER: u8 = 13;

/// `enc(τ, µ, hi, lo) = LE32(lo) ‖ LE24(hi) ‖ LE8(τ + 32µ) ‖ 0^64`.
pub fn address(tag: u8, step: u8, hi: u32, lo: u32) -> Value {
    assert!(tag < 32 && step < 8 && hi < (1 << 24));
    let mut a = [0u8; N];
    a[..4].copy_from_slice(&lo.to_le_bytes());
    a[4..7].copy_from_slice(&hi.to_le_bytes()[..3]);
    a[7] = tag | step << 5;
    a
}

/// `hi_ℓ(a) = a + 2^23·ℓ`: the top layer sets bit 23 of `hi`.
pub fn layer_hi(layer: usize, a: u32) -> u32 {
    a + ((layer as u32) << 23)
}

/// `Th(P, A, M)`: the first 16 bytes of `H(P ‖ A ‖ M)`.
pub fn th(hash: XmssHash, pp: &Value, addr: &Value, parts: &[&[u8]]) -> Value {
    let mut buf = Vec::with_capacity(2 * N + parts.iter().map(|p| p.len()).sum::<usize>());
    buf.extend_from_slice(pp);
    buf.extend_from_slice(addr);
    for p in parts {
        buf.extend_from_slice(p);
    }
    hash.hash(&buf)[..N].try_into().unwrap()
}

/// `LE128(i)`, the chain index suffix of a chain step.
pub fn le128(i: usize) -> Value {
    (i as u128).to_le_bytes()
}

/// One layer of a signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerSig {
    pub rho: Value,
    pub y: [Value; V],
    pub path: [Value; HEIGHT],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub idx: u32,
    /// Bottom, then top.
    pub layers: [LayerSig; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublicKey {
    pub root: Value,
    pub pp: Value,
}

impl PublicKey {
    pub fn to_bytes(&self) -> [u8; PK_LEN] {
        let mut out = [0u8; PK_LEN];
        out[..N].copy_from_slice(&self.root);
        out[N..].copy_from_slice(&self.pp);
        out
    }

    pub fn from_bytes(bytes: &[u8; PK_LEN]) -> Self {
        PublicKey {
            root: bytes[..N].try_into().unwrap(),
            pp: bytes[N..].try_into().unwrap(),
        }
    }
}

impl Signature {
    /// leanVM's SSZ encoding: `LE32(idx)`, then each layer's `ρ ‖ y ‖ π`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(SIG_LEN);
        out.extend_from_slice(&self.idx.to_le_bytes());
        for layer in &self.layers {
            out.extend_from_slice(&layer.rho);
            for v in layer.y.iter().chain(&layer.path) {
                out.extend_from_slice(v);
            }
        }
        out
    }

    /// `None` unless `bytes` is exactly [`SIG_LEN`] long; every such string
    /// parses.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != SIG_LEN {
            return None;
        }
        let value = |off: usize| -> Value { bytes[off..off + N].try_into().unwrap() };
        let layer = |base: usize| LayerSig {
            rho: value(base),
            y: std::array::from_fn(|i| value(base + N * (1 + i))),
            path: std::array::from_fn(|l| value(base + N * (1 + V + l))),
        };
        Some(Signature {
            idx: u32::from_le_bytes(bytes[..4].try_into().unwrap()),
            layers: [layer(4), layer(4 + LAYER_SIG_LEN)],
        })
    }
}

/// The digits of a digest if it is a codeword: `x_i = (LE⁻¹(D) >> 2i) & 3`,
/// digits 58..63 zero, and the first 58 summing to [`TARGET_SUM`].
pub fn codeword(digest: &Value) -> Option<[u8; V]> {
    let d = u128::from_le_bytes(*digest);
    if d >> (W * V) != 0 {
        return None;
    }
    let digits: [u8; V] = std::array::from_fn(|i| ((d >> (W * i)) & 3) as u8);
    (digits.iter().map(|&x| x as usize).sum::<usize>() == TARGET_SUM).then_some(digits)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The signature is not [`SIG_LEN`] bytes.
    BadLength,
    /// That layer's message digest is not a codeword.
    InvalidEncoding(usize),
    /// The top layer reached a root other than the public key's.
    RootMismatch,
}

/// Observes every `Th` call of a verification: a label, the full `H` input
/// and the 16-byte output.
pub type Trace<'a> = &'a mut dyn FnMut(&str, &[u8], &Value);

fn th_traced(
    hash: XmssHash,
    pp: &Value,
    addr: &Value,
    parts: &[&[u8]],
    label: impl FnOnce() -> String,
    trace: &mut Option<Trace>,
) -> Value {
    let out = th(hash, pp, addr, parts);
    if let Some(f) = trace {
        let mut input = [&pp[..], &addr[..]].concat();
        for p in parts {
            input.extend_from_slice(p);
        }
        f(&label(), &input, &out);
    }
    out
}

/// The address of the message digest, of a chain step leaving position
/// `step`, of the one-time key's leaf, and of the node at `level` (1..=16)
/// above key `e`.
pub fn msg_address(layer: usize, e: u32) -> Value {
    address(TAG_MSG, 0, layer_hi(layer, 0), e)
}
pub fn chain_address(layer: usize, e: u32, step: usize) -> Value {
    address(TAG_CHAIN, step as u8, layer_hi(layer, 0), e)
}
pub fn leaf_address(layer: usize, e: u32) -> Value {
    address(TAG_LEAF, 0, layer_hi(layer, 0), e)
}
pub fn node_address(layer: usize, e: u32, level: usize) -> Value {
    address(TAG_NODE, 0, layer_hi(layer, level as u32), e >> level)
}

/// One-time-key leaf then tree fold for key `e` of `layer`: the root reached,
/// or `None` if the message digest is not a codeword.
pub fn layer_root(
    hash: XmssHash,
    pp: &Value,
    layer: usize,
    e: u32,
    msg: &[u8],
    sig: &LayerSig,
    trace: &mut Option<Trace>,
) -> Option<Value> {
    let digest = th_traced(
        hash,
        pp,
        &msg_address(layer, e),
        &[msg, &sig.rho],
        || format!("L{layer} msg"),
        trace,
    );
    let digits = codeword(&digest)?;
    let mut ends = [[0u8; N]; V];
    for (i, end) in ends.iter_mut().enumerate() {
        let mut c = sig.y[i];
        for step in digits[i] as usize..CHAIN_END {
            c = th_traced(
                hash,
                pp,
                &chain_address(layer, e, step),
                &[&c, &le128(i)],
                || format!("L{layer} chain {i} step {step}"),
                trace,
            );
        }
        *end = c;
    }
    let mut node = th_traced(
        hash,
        pp,
        &leaf_address(layer, e),
        &[ends.as_flattened()],
        || format!("L{layer} leaf"),
        trace,
    );
    for level in 0..HEIGHT {
        let sibling = &sig.path[level];
        let (l, r) = if (e >> level) & 1 == 0 {
            (&node, sibling)
        } else {
            (sibling, &node)
        };
        node = th_traced(
            hash,
            pp,
            &node_address(layer, e, level + 1),
            &[l, r],
            || format!("L{layer} node {}", level + 1),
            trace,
        );
    }
    Some(node)
}

/// leanXMSS verification: the bottom one-time key `idx` signs `msg`, the top
/// one-time key `idx >> 16` signs the bottom tree's root, and the top tree
/// must reach `pk.root`.
pub fn verify(
    hash: XmssHash,
    pk: &PublicKey,
    msg: &[u8; 32],
    sig: &Signature,
    mut trace: Option<Trace>,
) -> Result<(), VerifyError> {
    let bottom = layer_root(hash, &pk.pp, 0, sig.idx, msg, &sig.layers[0], &mut trace)
        .ok_or(VerifyError::InvalidEncoding(0))?;
    let top = layer_root(
        hash,
        &pk.pp,
        1,
        sig.idx >> HEIGHT,
        &bottom,
        &sig.layers[1],
        &mut trace,
    )
    .ok_or(VerifyError::InvalidEncoding(1))?;
    if top == pk.root {
        Ok(())
    } else {
        Err(VerifyError::RootMismatch)
    }
}

pub fn verify_bytes(
    hash: XmssHash,
    pk: &[u8; PK_LEN],
    msg: &[u8; 32],
    sig: &[u8],
) -> Result<(), VerifyError> {
    let sig = Signature::from_bytes(sig).ok_or(VerifyError::BadLength)?;
    verify(hash, &PublicKey::from_bytes(pk), msg, &sig, None)
}
