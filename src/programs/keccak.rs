//! Keccak is a sequence of generic A*B+C layers with affine entry and exit maps.

use crate::description::{AffineBit, Component, Layer};

pub(super) fn wire(i: usize) -> AffineBit {
    AffineBit::wire(i as u32)
}
pub(super) fn bit(value: bool) -> AffineBit {
    AffineBit::constant(value)
}
pub(super) fn push(layer: &mut Layer, a: AffineBit, b: AffineBit, c: AffineBit) {
    layer.left.push(a);
    layer.right.push(b);
    layer.add.push(c);
}
pub(super) fn empty() -> Layer {
    Layer {
        left: Vec::new(),
        right: Vec::new(),
        add: Vec::new(),
    }
}

/// The Boolean matrix of theta, rho and pi, using the donor's lane conventions.
pub(super) fn linear_map() -> Vec<AffineBit> {
    let mut rows = vec![AffineBit::default(); 1600];
    for lane in 0..25 {
        let x = lane % 5;
        for z in 0..64 {
            let output = 64 * keccak256::PI[lane] + (z + keccak256::RHO[lane] as usize) % 64;
            let mut row = wire(64 * lane + z);
            for y in 0..5 {
                row = row.xor(wire(64 * ((x + 4) % 5 + 5 * y) + z));
                row = row.xor(wire(64 * ((x + 1) % 5 + 5 * y) + (z + 63) % 64));
            }
            rows[output] = row;
        }
    }
    rows
}

/// Recognize the exact 24-round donor prefix. Entry and residual maps may differ.
pub(crate) fn has_standard_prefix(component: &Component) -> bool {
    if component.initial.len() != 1600 || component.layers.len() < 24 {
        return false;
    }
    static LINEAR: std::sync::OnceLock<Vec<AffineBit>> = std::sync::OnceLock::new();
    let linear = LINEAR.get_or_init(linear_map);
    component.layers[..24]
        .iter()
        .enumerate()
        .all(|(round, layer)| {
            layer.left.len() == 1600
                && layer.right.len() == 1600
                && layer.add.len() == 1600
                && (0..1600).all(|j| {
                    layer.left[j].constant
                        && layer.left[j].terms == linear[leanvm_verifier::keccak::along(j, 1)].terms
                        && !layer.right[j].constant
                        && layer.right[j].terms
                            == linear[leanvm_verifier::keccak::along(j, 2)].terms
                        && layer.add[j].constant == (j < 64 && keccak256::RC[round] >> j & 1 != 0)
                        && layer.add[j].terms == linear[j].terms
                })
        })
}

#[cfg(not(feature = "flock"))]
pub(super) fn append_rounds(layers: &mut Vec<Layer>, carry_bits: usize) {
    let linear = linear_map();
    for round in 0..24 {
        let mut layer = empty();
        for j in 0..1600 {
            let a = leanvm_verifier::keccak::along(j, 1);
            let b = leanvm_verifier::keccak::along(j, 2);
            let iota = j < 64 && keccak256::RC[round] >> j & 1 == 1;
            push(
                &mut layer,
                linear[a].clone().xor(bit(true)),
                linear[b].clone(),
                linear[j].clone().xor(bit(iota)),
            );
        }
        for j in 0..carry_bits {
            push(&mut layer, bit(false), bit(false), wire(1600 + j));
        }
        layers.push(layer);
    }
}

/// Committed words are the expected 25 output lanes followed by the 25 input lanes.
#[cfg(not(feature = "flock"))]
pub fn permutation_component() -> Component {
    let mut layers = Vec::new();
    append_rounds(&mut layers, 0);
    Component {
        relation: Default::default(),
        witness_words: 50,
        initial: (0..1600).map(|j| wire(1600 + j)).collect(),
        layers,
        residual: (0..1600).map(|j| wire(j).xor(wire(1600 + j))).collect(),
        left: Vec::new(),
        right: Vec::new(),
    }
}

/// A callable full-state permutation, with arguments [output lanes, input lanes].
pub fn callable_component(id: u32) -> Component {
    let mut component = permutation_component();
    #[cfg(feature = "flock")]
    let arguments = (32..57)
        .map(crate::description::WordSource::Witness)
        .chain(permutation_input_sources().iter().cloned())
        .collect::<Vec<_>>();
    #[cfg(not(feature = "flock"))]
    let arguments = (0..50)
        .map(crate::description::WordSource::Witness)
        .collect::<Vec<_>>();
    component.right.push(
        [
            crate::description::WordSource::Constant(0),
            crate::description::WordSource::Constant(id as u64),
        ]
        .into_iter()
        .chain(arguments)
        .collect(),
    );
    component
}

/// Affine map from compact Flock witness words to the 25 Keccak input lanes.
#[cfg(feature = "flock")]
pub fn permutation_input_sources() -> &'static [crate::description::WordSource] {
    super::keccak_flock::input_sources()
}

#[cfg(feature = "flock")]
pub fn permutation_component() -> Component {
    super::keccak_flock::compile().clone()
}

#[cfg(feature = "prover")]
pub(crate) fn permutation_witness(words: Vec<u64>) -> crate::prover::witness::DenseWitness {
    #[cfg(feature = "flock")]
    {
        super::keccak_flock::witness(&words)
    }
    #[cfg(not(feature = "flock"))]
    crate::prover::witness::DenseWitness::new(words)
}
