//! A binary Keccak-256 Merkle tree. Leaf data is public read-once memory.
//! Components are indexed by subtree height; the root is the entry component.

use crate::Program;
#[cfg(feature = "prover")]
use crate::Statement;
use crate::description::Component;
#[cfg(feature = "prover")]
use crate::description::WordSource;

use super::keccak::{bit, empty, push, wire};

fn build_component(height: usize, permutation_id: usize) -> crate::compiler::CompiledComponent {
    let (words, preimage_words) = if height == 0 { (9, 4) } else { (15, 8) };
    let mut initial = (0..1600)
        .map(|j| {
            if j < preimage_words * 64 {
                wire(5 * 64 + j)
            } else {
                bit(j == preimage_words * 64 || j == 16 * 64 + 63)
            }
        })
        .collect::<Vec<_>>();
    // Only address arithmetic needs a working state beyond the permutation.
    if height > 0 {
        for word in [4, 13, 14] {
            initial.extend((0..64).map(|b| wire(64 * word + b)));
        }
    }
    let checks = if height > 0 {
        let original = |word: usize, b: usize| {
            wire(
                1600 + 64
                    * match word {
                        4 => 0,
                        13 => 1,
                        14 => 2,
                        _ => unreachable!(),
                    }
                    + b,
            )
        };
        let mut checks = empty();
        for j in 0..256 {
            push(&mut checks, bit(false), bit(false), wire(j));
        }
        push(&mut checks, bit(false), bit(false), original(14, 0));
        let step = 1u64 << (height - 1);
        for i in 0..64 {
            let a = original(4, i);
            let c = original(14, i);
            let constant = step >> i & 1 == 1;
            push(
                &mut checks,
                bit(false),
                bit(false),
                a.clone()
                    .xor(bit(constant))
                    .xor(c.clone())
                    .xor(original(13, i)),
            );
            let next = if i == 63 {
                bit(false)
            } else {
                original(14, i + 1)
            };
            push(
                &mut checks,
                a.clone().xor(bit(constant)),
                c,
                next.xor(if constant { a } else { bit(false) }),
            );
        }
        Some(checks)
    } else {
        None
    };
    let mut b = crate::compiler::ComponentBuilder::new(height as u32, words);
    if height == 0 {
        b.read_once(
            crate::compiler::Word(4),
            &(5..9).map(crate::compiler::Word).collect::<Vec<_>>(),
        );
    } else {
        for (digest, address) in [(5..9, 4), (9..13, 13)] {
            b.call(
                (height - 1) as u32,
                &digest
                    .chain([address])
                    .map(crate::compiler::Word)
                    .collect::<Vec<_>>(),
            );
        }
    }
    let input = initial[..1600]
        .chunks(64)
        .map(|bits| b.packed_word(bits.iter().cloned()))
        .collect::<Vec<_>>();
    let output = (0..25).map(|_| b.allocate_word()).collect::<Vec<_>>();
    for j in 0..256 {
        b.assert_zero(output[j / 64].bits().bit((j % 64) as u32).xor(wire(j)));
    }
    if let Some(checks) = checks {
        let substitute = |row: &crate::description::AffineBit| {
            let mut result = bit(row.constant);
            for &index in &row.terms {
                let index = index as usize;
                let term = if index < 1600 {
                    output[index / 64].bits().bit((index % 64) as u32)
                } else {
                    let word = [4, 13, 14][(index - 1600) / 64];
                    wire(word * 64 + (index - 1600) % 64)
                };
                result = result.xor(term);
            }
            result
        };
        for j in 256..checks.left.len() {
            let product = b.product(substitute(&checks.left[j]), substitute(&checks.right[j]));
            b.assert_zero(product.xor(substitute(&checks.add[j])));
        }
    }
    b.call(
        permutation_id as u32,
        &output.iter().chain(&input).copied().collect::<Vec<_>>(),
    );
    let mut built = b.finish();
    // The call exposes only the digest and address; preimages and carries are private.
    built.component.right[0].truncate(7);
    built
}

fn component(height: usize, permutation_id: usize) -> Component {
    build_component(height, permutation_id).component
}

pub fn program(height: usize) -> Program {
    assert!(height < 32);
    Program {
        version: crate::PROTOCOL_VERSION,
        entry: height as u32,
        components: (0..=height)
            .map(|h| component(h, height + 1))
            .chain([super::keccak::callable_component((height + 1) as u32)])
            .collect(),
    }
}

pub fn digest_words(bytes: &[u8; 32]) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap()))
}

#[cfg(feature = "prover")]
pub fn solve(leaves: &[[u8; 32]]) -> (Program, Statement, crate::prover::Execution, [u8; 32]) {
    use crate::prover::{Execution, witness::DenseWitness};
    assert!(leaves.len().is_power_of_two());
    let height = leaves.len().ilog2() as usize;
    let p = program(height);
    // This program family depends on tree height; choose its domain once at construction.
    let domain = p.digest().expect("serializable public program");
    let mut execution = Execution::new(&crate::prover::CompiledProgram::new(&p, domain));
    fn subtree(
        leaves: &[[u8; 32]],
        base: usize,
        height: usize,
        execution: &mut Execution,
        permutation_id: usize,
    ) -> [u8; 32] {
        if height == 0 {
            let digest = keccak256::hash(&leaves[0]);
            let words = digest_words(&digest)
                .into_iter()
                .chain([base as u64])
                .chain(digest_words(&leaves[0]))
                .collect();
            spawn(0, permutation_id, words, execution);
            digest
        } else {
            let half = leaves.len() / 2;
            let left = subtree(&leaves[..half], base, height - 1, execution, permutation_id);
            let right = subtree(
                &leaves[half..],
                base + half,
                height - 1,
                execution,
                permutation_id,
            );
            let input = [left, right].concat();
            let digest = keccak256::hash(&input);
            let mut carry = 0u64;
            let mut carries = 0u64;
            for i in 0..64 {
                carries |= carry << i;
                carry = (((base as u64 >> i) & 1) + ((half as u64 >> i) & 1) + carry) >> 1;
            }
            assert_eq!(carry, 0);
            let words = digest_words(&digest)
                .into_iter()
                .chain([base as u64])
                .chain(digest_words(&left))
                .chain(digest_words(&right))
                .chain([(base + half) as u64, carries])
                .collect();
            spawn(height, permutation_id, words, execution);
            digest
        }
    }
    fn spawn(height: usize, permutation_id: usize, words: Vec<u64>, execution: &mut Execution) {
        let built = build_component(height, permutation_id);
        let mut frame = built.witness.allocate(&words);
        built.witness.complete(&mut frame);
        let tuple = built.component.left.last().unwrap();
        let indices = tuple[2..]
            .iter()
            .map(|source| match source {
                WordSource::Witness(i) => *i as usize,
                _ => unreachable!(),
            })
            .collect::<Vec<_>>();
        let input: [u64; 25] = std::array::from_fn(|i| frame[indices[25 + i]]);
        let mut output = input;
        keccak256::keccak_f(&mut output);
        for i in 0..25 {
            frame[indices[i]] = output[i];
        }
        built.witness.complete(&mut frame);
        execution.spawn(height, DenseWitness::new(frame));
        execution.spawn(
            permutation_id,
            DenseWitness::new(super::keccak::permutation_witness(
                output.into_iter().chain(input).collect(),
            )),
        );
    }
    let root = subtree(leaves, 0, height, &mut execution, height + 1);
    let statement = Statement {
        counts: execution
            .components
            .iter()
            .map(|c| c.instances.len() as u32)
            .collect(),
        public_input: digest_words(&root).into_iter().chain([0]).collect(),
        initial_ram: Vec::new(),
        final_ram: Vec::new(),
        read_once: leaves
            .iter()
            .map(|leaf| digest_words(leaf).to_vec())
            .collect(),
        log_inv_rate: 1,
    };
    (p, statement, execution, root)
}
