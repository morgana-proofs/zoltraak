//! Expanding a suffix computes both child weights. Register a terminal child
//! here and pass a tree edge only to a child that will itself expand.
use super::{CELL, COORD, Definition, TREE, W};
use crate::dsl::typed::{ComponentBuilder, Scope, Word, lower_with};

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
fn register<'scope>(
    b: &mut Scope<'scope>,
    prefix: [Word<'scope>; 4],
    pos: Word<'scope>,
    value: [Word<'scope>; 2],
) {
    let [end] = b.advice_words("words", &[]);
    let cell = |time| {
        [
            prefix[0], prefix[1], prefix[2], prefix[3], pos, time, value[0], value[1],
        ]
    };
    b.send_words(CELL, &cell(Word::constant(0)));
    b.receive_words(CELL, &cell(end));
}

pub(super) fn node(expanded: Option<u8>) -> Definition {
    let definition = lower_with(3, |b| {
        let [key, lo, hi] = b.input_words();
        let value = [lo, hi];
        let prefix = [
            b.slice_words([&key], 0, 32)[0],
            b.slice_words([&key], 32, 2)[0],
            b.slice_words([&key], 34, 2)[0],
            b.slice_words([&key], 36, 2)[0],
        ];
        let [base] = b.slice_words([&key], BASE_SHIFT, HEAP_BITS);
        let [pos] = b.slice_words([&key], POS_SHIFT, HEAP_BITS);
        let edge = |base, pos, value| tree_edge(prefix, base, pos, value);
        b.receive_words(TREE, &edge(base, pos, value));
        register(b, prefix, pos, value);
        if let Some(mask) = expanded {
            let [x, y, time] = b.advice_words("words", &[]);
            let coord = |t| [
                prefix[0], prefix[1], prefix[2], prefix[3], base, t, x, y,
            ];
            let [next] = b.add_words32([&time], [&Word::constant(1)]);
            b.receive_words(COORD, &coord(time));
            b.send_words(COORD, &coord(next));
            let parent = b.words2field(&value);
            let factor = b.words2field(&[x, y]);
            let [high] = b.mul_fields([&parent], [&factor]);
            let [h0, h1] = b.field2words(&high).try_into().ok().expect("two field limbs");
            let hi = [h0, h1];
            let lo = b.xor_words(value.each_ref(), hi.each_ref());
            let [child_base, left] = b.rotate_words_left([&base, &pos], 1);
            for (j, weight) in [lo, hi].into_iter().enumerate() {
                let [child] = b.xor_words([&left], [&Word::constant(j as u64)]);
                if mask & (1 << j) != 0 {
                    b.send_words(TREE, &edge(child_base, child, weight));
                } else {
                    register(b, prefix, child, weight);
                }
            }
        }
    }).expect("valid recursive tree node");
    Definition::word(None, 3, 0, definition)
}

fn tree_edge<'scope>(
    prefix: [Word<'scope>; 4],
    base: Word<'scope>,
    pos: Word<'scope>,
    [lo, hi]: [Word<'scope>; 2],
) -> [Word<'scope>; 8] {
    [prefix[0], prefix[1], prefix[2], prefix[3], base, pos, lo, hi]
}
