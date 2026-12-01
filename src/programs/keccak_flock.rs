//! Flat Boolean constraints with each Keccak round stored in the witness.

use crate::compiler::{CompiledComponent, ComponentBuilder, Word};
use crate::description::AffineBit;

pub(super) fn compile() -> &'static CompiledComponent {
    static COMPILED: std::sync::OnceLock<CompiledComponent> = std::sync::OnceLock::new();
    COMPILED.get_or_init(build)
}

fn build() -> CompiledComponent {
    let mut builder = ComponentBuilder::new(0, 50);
    let mut state = (1600..3200).map(AffineBit::wire).collect::<Vec<_>>();
    let linear = super::keccak::linear_map();
    for round in 0..24 {
        let mapped = linear
            .iter()
            .map(|row| {
                row.terms
                    .iter()
                    .fold(AffineBit::constant(row.constant), |value, &index| {
                        value.xor(state[index as usize].clone())
                    })
            })
            .collect::<Vec<_>>();
        let outputs = (0..1600)
            .map(|j| {
                let a = leanvm_verifier::keccak::along(j, 1);
                let b = leanvm_verifier::keccak::along(j, 2);
                builder
                    .product(
                        mapped[a].clone().xor(AffineBit::constant(true)),
                        mapped[b].clone(),
                    )
                    .xor(mapped[j].clone())
                    .xor(AffineBit::constant(
                        j < 64 && keccak256::RC[round] >> j & 1 == 1,
                    ))
            })
            .collect::<Vec<_>>();
        let words = outputs
            .chunks(64)
            .map(|bits| builder.packed_word(bits.iter().cloned()))
            .collect::<Vec<_>>();
        state = words
            .iter()
            .flat_map(|word| (0..64).map(move |bit| word.bits().bit(bit)))
            .collect();
    }
    for (j, computed) in state.into_iter().enumerate() {
        builder.assert_zero(computed.xor(Word((j / 64) as u32).bits().bit((j % 64) as u32)));
    }
    let mut compiled = builder.finish();
    // The raw permutation has no incoming port. callable_component adds its ID.
    compiled.component.right.clear();
    compiled
}
