//! The standalone `Keccak-f[1600]` permutation and its ordinary RCS call port.
use crate::description::{Component, Relation, WordSource};
pub(crate) const HALF_ROUNDS: usize = keccak256::ROUNDS / 2;

/// Frames contain expected output lanes followed by input lanes. The call carries input then output.
pub fn callable_permutation(id: usize) -> Component {
    let port = [WordSource::Constant(0), WordSource::Constant(id as u64)]
        .into_iter()
        .chain((25..50).chain(0..25).map(WordSource::Witness))
        .collect();
    Component {
        subcircuits: vec![],
        witness_words: 50,
        relation: Relation::Keccak,
        left: vec![],
        right: vec![port],
    }
}
