//! Expanding a suffix computes both child weights. Register a terminal child
//! here and pass a tree edge only to a child that will itself expand.
use super::{CELL, COORD, Definition, TREE, W};
use crate::dsl::{Builder, Word};

const HEAP_BITS: u8 = (W + 1) as u8;
const BASE_SHIFT: u8 = 38;
const POS_SHIFT: u8 = BASE_SHIFT + HEAP_BITS;
const _: () = assert!(POS_SHIFT + HEAP_BITS <= 64);

#[cfg(feature = "prover")]
pub(super) fn key(header: &[u64], depth: usize, pos: usize) -> u64 {
    let [child, query, axis, chunk] = header[..4] else {
        unreachable!()
    };
    debug_assert!(child <= u64::from(u32::MAX) && query < 4 && axis < 4 && chunk < 4);
    child
        | (query << 32)
        | (axis << 34)
        | (chunk << 36)
        | ((1 << depth) << BASE_SHIFT)
        | ((pos as u64) << POS_SHIFT)
}

// A cell's complete history has one issuer and a strictly advancing read
// counter. An unread sibling gets the same start and end tuple.
fn register(b: &mut Builder, prefix: [Word; 4], pos: Word, value: [Word; 2]) {
    let end = b.advice("words", &[], 1)[0];
    let cell = |time| {
        [
            prefix[0], prefix[1], prefix[2], prefix[3], pos, time, value[0], value[1],
        ]
    };
    b.send(CELL, &cell(Word::constant(0)));
    b.receive(CELL, &cell(end));
}

pub(super) fn node(expanded: Option<u8>) -> Definition {
    let mut b = Builder::new(3);
    let key = b.input(0);
    let prefix = [
        b.slice(key, 0, 32),
        b.slice(key, 32, 2),
        b.slice(key, 34, 2),
        b.slice(key, 36, 2),
    ];
    let base = b.slice(key, BASE_SHIFT, HEAP_BITS);
    let pos = b.slice(key, POS_SHIFT, HEAP_BITS);
    let value = [b.input(1), b.input(2)];
    let edge = |base, pos, v: [Word; 2]| {
        [
            prefix[0], prefix[1], prefix[2], prefix[3], base, pos, v[0], v[1],
        ]
    };
    b.receive(TREE, &edge(base, pos, value));
    register(&mut b, prefix, pos, value);
    if let Some(mask) = expanded {
        let a = b.advice("words", &[], 3);
        let coord = |t| {
            [
                prefix[0], prefix[1], prefix[2], prefix[3], base, t, a[0], a[1],
            ]
        };
        let next = b.add32(a[2], Word::constant(1));
        b.receive(COORD, &coord(a[2]));
        b.send(COORD, &coord(next));
        let hi = b.mul128(value, [a[0], a[1]]);
        let lo = [b.xor(value[0], hi[0]), b.xor(value[1], hi[1])];
        let child_base = b.rotate_left(base, 1);
        let left = b.rotate_left(pos, 1);
        for (j, weight) in [lo, hi].into_iter().enumerate() {
            let child = b.xor(left, Word::constant(j as u64));
            if mask & (1 << j) != 0 {
                b.send(TREE, &edge(child_base, child, weight));
            } else {
                register(&mut b, prefix, child, weight);
            }
        }
    }
    Definition::word(None, 3, 0, b.finish_permutation(&[]))
}
