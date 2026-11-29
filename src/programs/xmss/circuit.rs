use crate::Program;
use crate::compiler::{Bits, ComponentBuilder as Builder, WitnessPlan, Word};
use crate::description::{AffineBit, Component, WordSource};

pub(super) const ROOT: usize = 0;
pub(super) const BATCH: usize = 1;
pub(super) const BATCH_DONE: usize = 2;
pub(super) const VERIFY: usize = 3;
pub(super) const CHAIN: usize = 4;
pub(super) const WOTS: usize = 8;
pub(super) const PATH: usize = 10;
pub(super) const PATH_DONE: usize = 11;
pub(super) const LEAF: usize = 12;
pub(super) const HASH_CHAIN: usize = 13;
pub(super) const HASH_NODE: usize = 14;
pub(super) const HASH_MESSAGE: usize = 15;
pub(super) const ABSORB: usize = 17;
pub(super) const FINISH: usize = 18;

#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(super) enum Locals {
    None,
    Root {
        done: Bits,
    },
    Batch {
        remaining: Word,
        done: Bits,
    },
    Verify {
        public_key: [Word; 4],
        message: [Word; 4],
        index: Word,
        bottom_leaf: [Word; 2],
        bottom_root: [Word; 2],
        top_leaf: [Word; 2],
    },
    Wots {
        randomizer: [Word; 2],
        digest: [Word; 2],
        values: Vec<Word>,
        ends: Vec<Word>,
    },
    Chain {
        next: [Word; 2],
    },
    Path {
        sibling: [Word; 2],
        next: [Word; 2],
    },
    Leaf {
        states: Vec<Word>,
    },
}
#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(super) struct Function {
    pub plan: Option<WitnessPlan>,
    pub locals: Locals,
}

fn bits(word: Word) -> impl Iterator<Item = AffineBit> {
    (0..64).map(move |i| word.bits().bit(i))
}
fn constant(value: bool) -> AffineBit {
    AffineBit::constant(value)
}
fn words<const N: usize>(b: &mut Builder) -> [Word; N] {
    std::array::from_fn(|_| b.allocate_word())
}
fn eq(b: &mut Builder, a: Word, c: Word) {
    for (a, c) in bits(a).zip(bits(c)) {
        b.assert_zero(a.xor(c));
    }
}
fn zeros(b: &mut Builder, word: Word, from: u32) {
    for i in from..64 {
        b.assert_zero(word.bits().bit(i));
    }
}
fn fixed(b: &mut Builder, word: Word, start: u32, count: u32, value: u64) {
    for i in 0..count {
        b.assert_zero(
            word.bits()
                .bit(start + i)
                .xor(constant(value >> i & 1 != 0)),
        );
    }
}
fn finish(b: Builder, locals: Locals) -> (Component, Function) {
    let built = b.finish();
    (
        built.component,
        Function {
            plan: Some(built.witness),
            locals,
        },
    )
}
fn call(b: &mut Builder, target: usize, args: impl IntoIterator<Item = Word>) {
    b.call(target as u32, &args.into_iter().collect::<Vec<_>>());
}

fn batch_root() -> (Component, Function) {
    let mut b = Builder::new(ROOT as u32, 1);
    zeros(&mut b, Word(0), 32);
    let done = b.allocate_bits(1);
    let target = b.packed_word([done.bit(0).xor(constant(true)), done.bit(0)]);
    b.call_sources(
        target.source(),
        &[WordSource::Constant(0), Word(0).source()],
    );
    finish(b, Locals::Root { done })
}
fn batch() -> (Component, Function) {
    let mut b = Builder::new(BATCH as u32, 2);
    zeros(&mut b, Word(0), 32);
    zeros(&mut b, Word(1), 32);
    let remaining = b.allocate_word();
    zeros(&mut b, remaining, 32);
    let incremented = b.increment(remaining.low32());
    for i in 0..32 {
        b.assert_zero(incremented.bit(i).xor(Word(1).bits().bit(i)));
    }
    let address = b.increment(Word(0).low32());
    let address = b.packed_word((0..32).map(|i| address.bit(i)));
    let done = b.allocate_bits(1);
    let target = b.packed_word([done.bit(0).xor(constant(true)), done.bit(0)]);
    call(&mut b, VERIFY, [Word(0)]);
    b.dynamic_call(target, &[address, remaining]);
    finish(b, Locals::Batch { remaining, done })
}
fn batch_done() -> (Component, Function) {
    let mut b = Builder::new(BATCH_DONE as u32, 2);
    zeros(&mut b, Word(1), 0);
    finish(b, Locals::None)
}
fn verify() -> (Component, Function) {
    let mut b = Builder::new(VERIFY as u32, 1);
    let public_key = words::<4>(&mut b);
    let message = words::<4>(&mut b);
    b.read_once(
        Word(0),
        &[public_key.as_slice(), message.as_slice()].concat(),
    );
    let index = b.allocate_word();
    zeros(&mut b, index, 32);
    let bottom_leaf = words::<2>(&mut b);
    let bottom_root = words::<2>(&mut b);
    let top_leaf = words::<2>(&mut b);
    let pp = &public_key[2..];
    call(
        &mut b,
        WOTS,
        pp.iter()
            .copied()
            .chain([index])
            .chain(message)
            .chain(bottom_leaf),
    );
    call(
        &mut b,
        PATH,
        pp.iter()
            .copied()
            .chain([index])
            .chain(bottom_leaf)
            .chain(bottom_root),
    );
    let top = b.packed_word(
        (0..16)
            .map(|i| index.bits().bit(i + 16))
            .chain((16..32).map(|_| constant(false)))
            .chain([constant(true)]),
    );
    call(
        &mut b,
        WOTS + 1,
        pp.iter()
            .copied()
            .chain([top])
            .chain(bottom_root)
            .chain(top_leaf),
    );
    call(
        &mut b,
        PATH,
        pp.iter()
            .copied()
            .chain([top])
            .chain(top_leaf)
            .chain(public_key[..2].iter().copied()),
    );
    finish(
        b,
        Locals::Verify {
            public_key,
            message,
            index,
            bottom_leaf,
            bottom_root,
            top_leaf,
        },
    )
}

fn and(b: &mut Builder, a: AffineBit, c: AffineBit) -> AffineBit {
    if a.terms.is_empty() {
        return if a.constant { c } else { a };
    }
    if c.terms.is_empty() {
        return if c.constant { a } else { c };
    }
    b.product(a, c)
}
fn wots(layer: usize) -> (Component, Function) {
    let message_words = if layer == 0 { 4 } else { 2 };
    let inputs = 5 + message_words;
    let mut b = Builder::new((WOTS + layer) as u32, inputs);
    fixed(&mut b, Word(2), 32, 1, layer as u64);
    zeros(&mut b, Word(2), 33);
    let randomizer = words::<2>(&mut b);
    let digest = words::<2>(&mut b);
    call(
        &mut b,
        HASH_MESSAGE + layer,
        (0..3 + message_words)
            .map(|i| Word(i as u32))
            .chain(randomizer)
            .chain(digest),
    );
    let values = (0..116).map(|_| b.allocate_word()).collect::<Vec<_>>();
    let ends = (0..116).map(|_| b.allocate_word()).collect::<Vec<_>>();
    let digest_bit = |i: usize| digest[i / 64].bits().bit((i % 64) as u32);
    for i in 116..128 {
        b.assert_zero(digest_bit(i));
    }
    let mut sum = vec![constant(false); 8];
    for i in 0..58 {
        let mut carry = constant(false);
        for (j, acc) in sum.iter_mut().enumerate() {
            let digit = if j < 2 {
                digest_bit(2 * i + j)
            } else {
                constant(false)
            };
            let value = acc.clone().xor(digit.clone()).xor(carry.clone());
            carry = and(&mut b, acc.clone(), digit.clone()).xor(and(
                &mut b,
                acc.clone().xor(digit),
                carry,
            ));
            *acc = value;
        }
        b.assert_zero(carry);
        let context = b.packed_word(
            (0..33)
                .map(|k| Word(2).bits().bit(k))
                .chain((0..6).map(|k| constant(i >> k & 1 != 0)))
                .chain([digest_bit(2 * i), digest_bit(2 * i + 1)]),
        );
        let target = b.packed_word([digest_bit(2 * i), digest_bit(2 * i + 1), constant(true)]);
        b.dynamic_call(
            target,
            &[
                Word(0),
                Word(1),
                context,
                values[2 * i],
                values[2 * i + 1],
                ends[2 * i],
                ends[2 * i + 1],
            ],
        );
    }
    for (i, value) in sum.into_iter().enumerate() {
        b.assert_zero(value.xor(constant(106 >> i & 1 != 0)));
    }
    call(
        &mut b,
        LEAF,
        (0..3)
            .map(Word)
            .chain(ends.iter().copied())
            .chain([Word((inputs - 2) as u32), Word((inputs - 1) as u32)]),
    );
    finish(
        b,
        Locals::Wots {
            randomizer,
            digest,
            values,
            ends,
        },
    )
}

fn chain(position: usize) -> (Component, Function) {
    let mut b = Builder::new((CHAIN + position) as u32, 7);
    fixed(&mut b, Word(2), 39, 2, position as u64);
    zeros(&mut b, Word(2), 41);
    if position == 3 {
        eq(&mut b, Word(3), Word(5));
        eq(&mut b, Word(4), Word(6));
        return finish(b, Locals::None);
    }
    let next = words::<2>(&mut b);
    call(&mut b, HASH_CHAIN, (0..5).map(Word).chain(next));
    let context = b.packed_word(
        (0..39)
            .map(|k| Word(2).bits().bit(k))
            .chain((0..2).map(|k| constant((position + 1) >> k & 1 != 0))),
    );
    call(
        &mut b,
        CHAIN + position + 1,
        [
            Word(0),
            Word(1),
            context,
            next[0],
            next[1],
            Word(5),
            Word(6),
        ],
    );
    finish(b, Locals::Chain { next })
}

fn path(done: bool) -> (Component, Function) {
    let mut b = Builder::new(if done { PATH_DONE } else { PATH } as u32, 7);
    zeros(&mut b, Word(2), 38);
    if done {
        fixed(&mut b, Word(2), 33, 5, 16);
        eq(&mut b, Word(3), Word(5));
        eq(&mut b, Word(4), Word(6));
        return finish(b, Locals::None);
    }
    fixed(&mut b, Word(2), 37, 1, 0);
    let sibling = words::<2>(&mut b);
    let mut left = Vec::new();
    let mut right = Vec::new();
    for (j, &c) in sibling.iter().enumerate() {
        let a = Word(3 + j as u32);
        let switches = (0..64)
            .map(|k| {
                and(
                    &mut b,
                    Word(2).bits().bit(0),
                    a.bits().bit(k).xor(c.bits().bit(k)),
                )
            })
            .collect::<Vec<_>>();
        left.push(
            b.packed_word((0..64).map(|k| a.bits().bit(k).xor(switches[k as usize].clone()))),
        );
        right.push(
            b.packed_word((0..64).map(|k| c.bits().bit(k).xor(switches[k as usize].clone()))),
        );
    }
    let mut level = Vec::new();
    let mut carry = constant(true);
    for i in 0..4 {
        let bit = Word(2).bits().bit(33 + i);
        level.push(bit.clone().xor(carry.clone()));
        carry = and(&mut b, bit, carry);
    }
    level.push(carry);
    let context = b.packed_word(
        (0..31)
            .map(|k| Word(2).bits().bit(k + 1))
            .chain([constant(false), Word(2).bits().bit(32)])
            .chain(level.clone()),
    );
    let next = words::<2>(&mut b);
    call(
        &mut b,
        HASH_NODE,
        [Word(0), Word(1), context]
            .into_iter()
            .chain(left)
            .chain(right)
            .chain(next),
    );
    // IDs 10 and 11 differ only in their low bit.
    let target = b.packed_word([
        level[4].clone(),
        constant(true),
        constant(false),
        constant(true),
    ]);
    b.dynamic_call(
        target,
        &[
            Word(0),
            Word(1),
            context,
            next[0],
            next[1],
            Word(5),
            Word(6),
        ],
    );
    finish(b, Locals::Path { sibling, next })
}

fn leaf() -> (Component, Function) {
    let mut b = Builder::new(LEAF as u32, 121);
    let address = b.packed_word(
        (0..32)
            .map(|k| Word(2).bits().bit(k))
            .chain((32..55).map(|_| constant(false)))
            .chain([Word(2).bits().bit(32)])
            .chain((0..8).map(|i| constant(2 >> i & 1 != 0))),
    );
    let states = (0..175).map(|_| b.allocate_word()).collect::<Vec<_>>();
    let message = [
        Word(0).source(),
        Word(1).source(),
        address.source(),
        WordSource::Constant(0),
    ]
    .into_iter()
    .chain((3..119).map(|i| Word(i).source()))
    .collect::<Vec<_>>();
    for block in 0..8 {
        let mut arguments = if block == 0 {
            vec![WordSource::Constant(0); 25]
        } else {
            states[25 * (block - 1)..25 * block]
                .iter()
                .map(|w| w.source())
                .collect()
        };
        if block < 7 {
            arguments.extend_from_slice(&message[17 * block..17 * (block + 1)]);
            arguments.extend(
                states[25 * block..25 * (block + 1)]
                    .iter()
                    .map(|w| w.source()),
            );
            b.call_sources(WordSource::Constant(ABSORB as u64), &arguments);
        } else {
            arguments.push(message[119]);
            arguments.push(WordSource::Constant(1));
            arguments.extend([WordSource::Constant(0); 14]);
            arguments.push(WordSource::Constant(1 << 63));
            arguments.extend([Word(119).source(), Word(120).source()]);
            b.call_sources(WordSource::Constant(FINISH as u64), &arguments);
        }
    }
    finish(b, Locals::Leaf { states })
}

fn keccak(id: usize) -> (Component, Function) {
    let (inputs, out_word, out_bits) = match id {
        HASH_CHAIN => (7, 5, 128),
        HASH_NODE => (9, 7, 128),
        HASH_MESSAGE => (11, 9, 128),
        16 => (9, 7, 128),
        ABSORB => (67, 42, 1600),
        FINISH => (44, 42, 128),
        _ => unreachable!(),
    };
    let mut initial = vec![constant(false); 1600];
    let mut copy_word = |state: usize, witness: usize| {
        for i in 0..64 {
            initial[64 * state + i] = AffineBit::wire((64 * witness + i) as u32);
        }
    };
    if id == ABSORB || id == FINISH {
        for lane in 0..25 {
            copy_word(lane, lane);
        }
        for lane in 0..17 {
            for i in 0..64 {
                initial[64 * lane + i] = initial[64 * lane + i]
                    .clone()
                    .xor(AffineBit::wire((64 * (25 + lane) + i) as u32));
            }
        }
    } else {
        copy_word(0, 0);
        copy_word(1, 1);
        let msg_words = if id == HASH_MESSAGE { 4 } else { 2 };
        let payload = if id == HASH_CHAIN {
            2
        } else if id == HASH_NODE {
            4
        } else {
            msg_words + 2
        };
        for lane in 0..payload {
            copy_word(4 + lane, 3 + lane);
        }
        if id == HASH_CHAIN {
            for i in 0..6 {
                initial[6 * 64 + i] = Word(2).bits().bit(33 + i as u32);
            }
        }
        for i in 0..32 {
            initial[2 * 64 + i] = Word(2).bits().bit(i as u32);
        }
        initial[2 * 64 + 55] = Word(2).bits().bit(32);
        let hash_type = if id == HASH_CHAIN {
            1
        } else if id == HASH_NODE {
            3
        } else {
            12
        };
        for i in 0..5 {
            initial[2 * 64 + 56 + i] = constant(hash_type >> i & 1 != 0);
        }
        if id == HASH_CHAIN {
            for i in 0..2 {
                initial[2 * 64 + 61 + i] = Word(2).bits().bit(39 + i as u32);
            }
        }
        if id == HASH_NODE {
            for i in 0..5 {
                initial[2 * 64 + 32 + i] = Word(2).bits().bit(33 + i as u32);
            }
        }
        let bytes = if id == HASH_CHAIN {
            64
        } else {
            32 + payload * 8
        };
        initial[bytes * 8] = constant(true);
        initial[16 * 64 + 63] = constant(true);
    }
    let mut layers = Vec::new();
    super::super::keccak::append_rounds(&mut layers, 0);
    let component = Component {
        witness_words: inputs,
        initial,
        layers,
        residual: (0..out_bits)
            .map(|j| {
                AffineBit::wire(j as u32).xor(AffineBit::wire((1600 + 64 * out_word + j) as u32))
            })
            .collect(),
        left: Vec::new(),
        right: vec![
            [WordSource::Constant(0), WordSource::Constant(id as u64)]
                .into_iter()
                .chain((0..inputs).map(WordSource::Witness))
                .collect(),
        ],
    };
    (
        component,
        Function {
            plan: None,
            locals: Locals::None,
        },
    )
}

pub(super) fn build() -> (Program, Vec<Function>) {
    let mut all = vec![batch_root(), batch(), batch_done(), verify()];
    all.extend((0..4).map(chain));
    all.extend((0..2).map(wots));
    all.extend([path(false), path(true), leaf()]);
    all.extend((HASH_CHAIN..=FINISH).map(keccak));
    let (components, functions) = all.into_iter().unzip();
    (
        Program {
            version: 4,
            entry: ROOT as u32,
            components,
        },
        functions,
    )
}
