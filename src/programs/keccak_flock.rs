//! Flat Boolean constraints with each Keccak round stored in the witness.

use crate::compiler::{CompiledComponent, ComponentBuilder, Word};
use crate::description::AffineBit;

struct Keccak {
    compiled: CompiledComponent,
    #[cfg(feature = "prover")]
    rounds: [RoundWitness; 24],
    #[cfg(feature = "prover")]
    constant_one: usize,
}

#[cfg(feature = "prover")]
#[derive(Debug)]
struct RoundWitness {
    products: [Word; 25],
    state: [Word; 25],
}

fn compiled() -> &'static Keccak {
    static COMPILED: std::sync::OnceLock<Keccak> = std::sync::OnceLock::new();
    COMPILED.get_or_init(build)
}

pub(super) fn compile() -> &'static CompiledComponent {
    &compiled().compiled
}

/// Fill the existing bit-level circuit's witness with whole-lane operations.
/// The compiler records the destinations, so this does not depend on fixed
/// witness offsets or change the circuit's constraints and auxiliary wires.
#[cfg(feature = "prover")]
pub(super) fn witness(arguments: &[u64]) -> crate::prover::witness::DenseWitness {
    let plan = compiled();
    let mut witness = plan.compiled.witness.allocate(arguments);
    let mut operands = [vec![0; witness.len()], vec![0; witness.len()]];
    let mut state: [u64; 25] = arguments[25..].try_into().unwrap();
    for (round, layout) in plan.rounds.iter().enumerate() {
        let columns: [u64; 5] = std::array::from_fn(|x| {
            state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20]
        });
        let delta: [u64; 5] =
            std::array::from_fn(|x| columns[(x + 4) % 5] ^ columns[(x + 1) % 5].rotate_left(1));
        let mut mapped = [0u64; 25];
        for lane in 0..25 {
            mapped[keccak256::PI[lane]] =
                (state[lane] ^ delta[lane % 5]).rotate_left(keccak256::RHO[lane] as u32);
        }
        for lane in 0..25 {
            let row = lane / 5 * 5;
            let a = !mapped[row + (lane + 1) % 5];
            let b = mapped[row + (lane + 2) % 5];
            operands[0][layout.products[lane].0 as usize] = a;
            operands[1][layout.products[lane].0 as usize] = b;
            let product = a & b;
            witness[layout.products[lane].0 as usize] = product;
            state[lane] = mapped[lane] ^ product;
        }
        state[0] ^= keccak256::RC[round];
        for (word, &value) in layout.state.iter().zip(&state) {
            witness[word.0 as usize] = value;
        }
    }
    // Linear-check auxiliaries are zero in the allocated witness. The only
    // additional recipe needed here is the compiler's constant-one wire.
    witness[plan.constant_one / 64] |= 1 << (plan.constant_one % 64);
    plan.compiled
        .witness
        .finish_operands(&witness, &mut operands);
    crate::prover::witness::DenseWitness::completed(
        witness,
        crate::compiler::WitnessAux {
            operands: Some(operands),
        },
    )
}

fn build() -> Keccak {
    let mut builder = ComponentBuilder::new(0, 50);
    let mut state = (1600..3200).map(AffineBit::wire).collect::<Vec<_>>();
    let linear = super::keccak::linear_map();
    #[cfg(feature = "prover")]
    let mut rounds = Vec::with_capacity(24);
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
        #[cfg(feature = "prover")]
        let mut product_bits = Vec::with_capacity(1600);
        let outputs = (0..1600)
            .map(|j| {
                let a = leanvm_verifier::keccak::along(j, 1);
                let b = leanvm_verifier::keccak::along(j, 2);
                let product = builder.product(
                    mapped[a].clone().xor(AffineBit::constant(true)),
                    mapped[b].clone(),
                );
                #[cfg(feature = "prover")]
                {
                    assert!(!product.constant && product.terms.len() == 1);
                    product_bits.push(product.terms[0]);
                }
                product.xor(mapped[j].clone()).xor(AffineBit::constant(
                    j < 64 && keccak256::RC[round] >> j & 1 == 1,
                ))
            })
            .collect::<Vec<_>>();
        let words = outputs
            .chunks(64)
            .map(|bits| builder.packed_word(bits.iter().cloned()))
            .collect::<Vec<_>>();
        #[cfg(feature = "prover")]
        rounds.push(RoundWitness {
            products: std::array::from_fn(|lane| {
                let bits = &product_bits[64 * lane..64 * (lane + 1)];
                assert_eq!(bits[0] % 64, 0);
                assert!(
                    bits.iter()
                        .enumerate()
                        .all(|(b, &i)| i == bits[0] + b as u32)
                );
                Word(bits[0] / 64)
            }),
            state: words.as_slice().try_into().unwrap(),
        });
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
    #[cfg(feature = "prover")]
    let constant_one = compiled.component.layers[0]
        .left
        .iter()
        .zip(&compiled.component.layers[0].right)
        .position(|(a, b)| a.constant && a.terms.is_empty() && b.constant && b.terms.is_empty())
        .expect("Flock constant-one wire");
    Keccak {
        compiled,
        #[cfg(feature = "prover")]
        rounds: rounds.try_into().unwrap(),
        #[cfg(feature = "prover")]
        constant_one,
    }
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use crate::prover::ComponentWitness;

    #[test]
    fn lane_witness_matches_every_word_of_the_generic_recipe_witness() {
        let mut seed = 0x8f3a_761d_42bc_e905u64;
        let mut cases = vec![[0; 25], [u64::MAX; 25], std::array::from_fn(|i| i as u64)];
        for bit in [0, 63, 64, 1599] {
            let mut input = [0; 25];
            input[bit / 64] = 1 << (bit % 64);
            cases.push(input);
        }
        for _ in 0..8 {
            cases.push(std::array::from_fn(|_| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed
            }));
        }
        let plan = compiled();
        for input in cases {
            let mut output = input;
            keccak256::keccak_f(&mut output);
            for corrupt_output in [false, true] {
                let mut arguments = output.into_iter().chain(input).collect::<Vec<_>>();
                if corrupt_output {
                    arguments[9] ^= 1 << 63;
                }
                let mut generic = plan.compiled.witness.allocate(&arguments);
                plan.compiled.witness.complete(&mut generic);
                let retained = witness(&arguments);
                let actual = retained.words().iter().map(|w| w.0).collect::<Vec<_>>();
                let reference = plan.compiled.witness.complete_retained(&mut generic);
                assert_eq!(
                    retained.check_operands().unwrap(),
                    reference
                        .operands
                        .as_ref()
                        .unwrap()
                        .each_ref()
                        .map(Vec::as_slice)
                );
                let ab = retained.check_operands().unwrap();
                let layer = &plan.compiled.component.layers[0];
                for (side, rows) in [&layer.left, &layer.right].into_iter().enumerate() {
                    for (bit, row) in rows.iter().enumerate() {
                        let expected = row.terms.iter().fold(u64::from(row.constant), |v, &i| {
                            v ^ ((actual[i as usize / 64] >> (i % 64)) & 1)
                        });
                        assert_eq!(
                            (ab[side][bit / 64] >> (bit % 64)) & 1,
                            expected,
                            "side={side}, bit={bit}"
                        );
                    }
                }
                assert_eq!(actual, generic);
                assert_eq!(&actual[..50], &arguments);
                let last = &plan.rounds[23].state;
                assert_eq!(last.map(|word| actual[word.0 as usize]), output);
            }
        }
    }
}
