//! A binary Keccak-256 Merkle tree. Leaf data is public read-once memory.
//! Components are indexed by subtree height; the root is the entry component.

use crate::Program;
#[cfg(feature = "prover")]
use crate::Statement;
use crate::description::{Component, WordSource};

use super::keccak::{bit, empty, push, wire};

fn component(height: usize) -> Component {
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
    let mut layers = Vec::new();
    super::keccak::append_rounds(&mut layers, if height == 0 { 0 } else { 192 });
    if height > 0 {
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
        layers.push(checks);
    }
    let width = layers.last().unwrap().left.len();
    let residual = (0..if height == 0 { 256 } else { width })
        .map(|j| {
            if j < 256 {
                wire(j).xor(wire(width + j))
            } else {
                wire(j)
            }
        })
        .collect();

    let mut right = vec![
        [WordSource::Constant(0), WordSource::Constant(height as u64)]
            .into_iter()
            .chain((0..5).map(WordSource::Witness))
            .collect(),
    ];
    let left = if height == 0 {
        right.push(
            [WordSource::Constant(2), WordSource::Witness(4)]
                .into_iter()
                .chain((5..9).map(WordSource::Witness))
                .collect(),
        );
        Vec::new()
    } else {
        [(5..9, 4), (9..13, 13)]
            .into_iter()
            .map(|(digest, address)| {
                [
                    WordSource::Constant(0),
                    WordSource::Constant(height as u64 - 1),
                ]
                .into_iter()
                .chain(digest.map(WordSource::Witness))
                .chain([WordSource::Witness(address)])
                .collect()
            })
            .collect()
    };
    Component {
        witness_words: words as u32,
        initial,
        layers,
        residual,
        left,
        right,
    }
}

pub fn program(height: usize) -> Program {
    assert!(height < 32);
    Program {
        version: crate::PROTOCOL_VERSION,
        entry: height as u32,
        components: (0..=height).map(component).collect(),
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
    ) -> [u8; 32] {
        if height == 0 {
            let digest = keccak256::hash(&leaves[0]);
            let words = digest_words(&digest)
                .into_iter()
                .chain([base as u64])
                .chain(digest_words(&leaves[0]))
                .collect();
            execution.spawn(0, DenseWitness::new(words));
            digest
        } else {
            let half = leaves.len() / 2;
            let left = subtree(&leaves[..half], base, height - 1, execution);
            let right = subtree(&leaves[half..], base + half, height - 1, execution);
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
            execution.spawn(height, DenseWitness::new(words));
            digest
        }
    }
    let root = subtree(leaves, 0, height, &mut execution);
    let statement = Statement {
        counts: (0..=height).map(|h| (leaves.len() >> h) as u32).collect(),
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
