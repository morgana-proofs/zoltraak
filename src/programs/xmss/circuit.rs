use crate::Program;
use crate::compiler::{Bits, ComponentBuilder as Builder, WitnessPlan, Word};
use crate::description::{AffineBit, Component, WordSource};

pub(super) const ROOT: usize = 0;
pub(super) const BATCH: usize = 1;
pub(super) const BATCH_DONE: usize = 2;
pub(super) const VERIFY: usize = 3;
pub(super) const CHAIN: usize = 4;
pub(super) const WOTS: usize = 8;
pub(super) const WOTS_BLOCK: usize = 9;
pub(super) const WOTS_DONE: usize = 10;
pub(super) const PATH: usize = 11;
pub(super) const PATH_DONE: usize = 12;
pub(super) const FIRST: usize = 13;
pub(super) const CARRY: usize = 14;
pub(super) const PLAIN: usize = 15;
pub(super) const FINISH: usize = 16;
pub(super) const SHORT: usize = 17;
pub(super) const FULL: usize = 18;
pub(super) const PERMUTATION: usize = 19;

// Each block supplies the next 17 rate words of the WOTS leaf hash. The first
// rate block also contains the four-word prefix; alternate blocks carry one
// endpoint word left over from a pair. Block seven contains only the padding.
pub(super) const CHAIN_STARTS: [usize; 8] = [0, 7, 15, 24, 32, 41, 49, 58];
#[cfg(feature = "prover")]
pub(super) const CHAIN_COUNTS: [usize; 8] = [7, 8, 9, 8, 9, 8, 9, 0];
pub(super) const FORMATTERS: [usize; 8] = [FIRST, CARRY, PLAIN, CARRY, PLAIN, CARRY, PLAIN, FINISH];

#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(super) enum Locals {
    None,
    #[cfg_attr(feature = "flock", allow(dead_code))]
    Keccak {
        input: Vec<Word>,
        output: Vec<Word>,
    },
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
    },
    WotsBlock {
        values: [Word; 18],
        ends: [Word; 18],
    },
    Chain {
        next: [Word; 2],
    },
    Path {
        sibling: [Word; 2],
        next: [Word; 2],
    },
    State {
        state: [Word; 25],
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

// Control and sponge-state messages use ordinary calls with distinct, constant
// first arguments. Keeping these ports separate lets the state bypass the WOTS
// controller, while its token binds the two messages at the next formatter.
fn finish_control(b: Builder, locals: Locals) -> (Component, Function) {
    let (mut component, function) = finish(b, locals);
    component.right[0].insert(2, WordSource::Constant(0));
    (component, function)
}
fn control_call(b: &mut Builder, target: WordSource, args: impl IntoIterator<Item = WordSource>) {
    let args = [WordSource::Constant(0)]
        .into_iter()
        .chain(args)
        .collect::<Vec<_>>();
    b.call_sources(target, &args);
}
fn state_port(component: &mut Component, id: usize, token: Word, state: &[Word; 25]) {
    component.right.push(
        [
            WordSource::Constant(0),
            WordSource::Constant(id as u64),
            WordSource::Constant(1),
            token.source(),
        ]
        .into_iter()
        .chain(state.iter().map(|w| w.source()))
        .collect(),
    );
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
    b.call_sources(
        WordSource::Constant(WOTS as u64),
        &[
            Word(0).source(),
            pp[0].source(),
            pp[1].source(),
            index.source(),
            message[0].source(),
            message[1].source(),
            message[2].source(),
            message[3].source(),
            bottom_leaf[0].source(),
            bottom_leaf[1].source(),
        ],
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
    b.call_sources(
        WordSource::Constant(WOTS as u64),
        &[
            Word(0).source(),
            pp[0].source(),
            pp[1].source(),
            top.source(),
            bottom_root[0].source(),
            bottom_root[1].source(),
            WordSource::Constant(0),
            WordSource::Constant(0),
            top_leaf[0].source(),
            top_leaf[1].source(),
        ],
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
// One shared short-hash frame: pp, a packed domain header, six rate
// words (lanes 4..9), and the two output words. The header carries the sparse
// address fields, chain ordinal, and lane-10 padding bit without extra words.
#[cfg(not(feature = "flock"))]
fn short_state(args: &[WordSource]) -> Vec<WordSource> {
    let mut initial = vec![constant(false); 1600];
    for (word, lane) in [0, 1, 2, 4, 5, 6, 7, 8, 9].into_iter().enumerate() {
        if lane == 2 {
            continue;
        }
        for bit in 0..64 {
            initial[64 * lane + bit] = args[word].bit(bit);
        }
    }
    let header = &args[2];
    for bit in 0..37 {
        initial[128 + bit] = header.bit(bit);
    }
    for bit in 55..63 {
        initial[128 + bit] = header.bit(bit - 18);
    }
    for bit in 0..6 {
        initial[384 + bit] = initial[384 + bit].clone().xor(header.bit(45 + bit));
    }
    initial[640] = header.bit(51);
    initial[1087] = constant(true);
    initial
        .chunks(64)
        .map(|bits| WordSource::Affine(bits.to_vec()))
        .collect()
}
fn short_call(
    b: &mut Builder,
    pp: [Word; 2],
    header: Word,
    payload: [WordSource; 6],
    output: [Word; 2],
) {
    let args = pp
        .into_iter()
        .map(Word::source)
        .chain([header.source()])
        .chain(payload)
        .chain(output.into_iter().map(Word::source))
        .collect::<Vec<_>>();
    b.call_sources(WordSource::Constant(SHORT as u64), &args);
}
fn hash_header(b: &mut Builder, context: Word, kind: u64) -> Word {
    b.packed_word((0..52).map(|i| match i {
        0..32 => context.bits().bit(i),
        32..37 if kind == 3 => context.bits().bit(i + 1),
        37 => context.bits().bit(32),
        38..43 => constant(kind >> (i - 38) & 1 != 0),
        43..45 if kind == 1 => context.bits().bit(i - 4),
        45..51 if kind == 1 => context.bits().bit(i - 12),
        51 if kind == 12 => context.bits().bit(32).xor(constant(true)),
        _ => constant(false),
    }))
}
fn leaf_address(b: &mut Builder, context: Word) -> Word {
    b.packed_word((0..64).map(|i| match i {
        0..32 => context.bits().bit(i),
        55 => context.bits().bit(32),
        57 => constant(true), // TWEAK_LEAF = 2.
        _ => constant(false),
    }))
}
fn select_word(b: &mut Builder, selector: AffineBit, yes: WordSource, no: WordSource) -> Word {
    let result = (0..64)
        .map(|i| {
            let no = no.bit(i);
            no.clone().xor(and(b, selector.clone(), yes.bit(i).xor(no)))
        })
        .collect::<Vec<_>>();
    b.packed_word(result)
}
fn wots() -> (Component, Function) {
    // claim address, pp, context, four message words, expected leaf.
    let mut b = Builder::new(WOTS as u32, 10);
    zeros(&mut b, Word(0), 32);
    zeros(&mut b, Word(3), 33);
    let randomizer = words::<2>(&mut b);
    let digest = words::<2>(&mut b);
    let layer = Word(3).bits().bit(32);
    let address = hash_header(&mut b, Word(3), 12);
    let lane6 = select_word(
        &mut b,
        layer.clone(),
        randomizer[0].source(),
        Word(6).source(),
    );
    let lane7 = select_word(
        &mut b,
        layer.clone(),
        randomizer[1].source(),
        Word(7).source(),
    );
    let lane8 = select_word(
        &mut b,
        layer.clone(),
        WordSource::Constant(1),
        randomizer[0].source(),
    );
    let lane9 = select_word(
        &mut b,
        layer.clone(),
        WordSource::Constant(0),
        randomizer[1].source(),
    );
    short_call(
        &mut b,
        [Word(1), Word(2)],
        address,
        [
            Word(4).source(),
            Word(5).source(),
            lane6.source(),
            lane7.source(),
            lane8.source(),
            lane9.source(),
        ],
        digest,
    );
    for i in 52..64 {
        b.assert_zero(digest[1].bits().bit(i));
    }
    // Four low bits count rate blocks; bit four is the XMSS layer, and the
    // remaining 32 bits identify the public claim, independently of its leaf.
    let token = b.packed_word(
        (0..4)
            .map(|_| constant(false))
            .chain([layer])
            .chain((0..32).map(|i| Word(0).bits().bit(i))),
    );
    control_call(
        &mut b,
        WordSource::Constant(WOTS_BLOCK as u64),
        [
            token.source(),
            Word(1).source(),
            Word(2).source(),
            Word(3).source(),
            digest[0].source(),
            digest[1].source(),
            WordSource::Constant(0),
            WordSource::Constant(0),
            Word(8).source(),
            Word(9).source(),
        ],
    );
    finish(b, Locals::Wots { randomizer, digest })
}
fn table_word(b: &mut Builder, selectors: &[AffineBit; 8], values: [usize; 8]) -> Word {
    b.packed_word((0..64).map(|i| {
        selectors
            .iter()
            .zip(values)
            .filter(|(_, value)| (*value as u64) >> i & 1 != 0)
            .fold(constant(false), |out, (selector, _)| {
                out.xor(selector.clone())
            })
    }))
}
fn wots_block() -> (Component, Function) {
    // token, pp, context, remaining digest, checksum, pending rate word, leaf.
    let mut b = Builder::new(WOTS_BLOCK as u32, 10);
    fixed(&mut b, Word(0), 3, 1, 0);
    zeros(&mut b, Word(6), 8);
    let values = words::<18>(&mut b);
    let ends = words::<18>(&mut b);
    let selectors = std::array::from_fn::<_, 8, _>(|value| {
        let mut out = constant(true);
        for i in 0..3 {
            out = and(
                &mut b,
                out,
                Word(0).bits().bit(i).xor(constant(value >> i & 1 == 0)),
            );
        }
        out
    });
    let first = selectors[0].clone();
    let carry_block = selectors[1]
        .clone()
        .xor(selectors[3].clone())
        .xor(selectors[5].clone());
    let plain = selectors[2]
        .clone()
        .xor(selectors[4].clone())
        .xor(selectors[6].clone());
    let active = selectors[7].clone().xor(constant(true));
    let start = (0..6)
        .map(|i| {
            selectors
                .iter()
                .zip(CHAIN_STARTS)
                .filter(|(_, value)| value >> i & 1 != 0)
                .fold(constant(false), |out, (selector, _)| {
                    out.xor(selector.clone())
                })
        })
        .collect::<Vec<_>>();
    let mut sum = (0..8).map(|i| Word(6).bits().bit(i)).collect::<Vec<_>>();
    for i in 0..9 {
        let enabled = match i {
            0..7 => active.clone(),
            7 => carry_block.clone().xor(plain.clone()),
            _ => plain.clone(),
        };
        let digits = [0, 1].map(|j| {
            and(
                &mut b,
                enabled.clone(),
                Word(4).bits().bit((2 * i + j) as u32),
            )
        });
        let mut c = constant(false);
        for (j, acc) in sum.iter_mut().enumerate() {
            let digit = digits.get(j).cloned().unwrap_or_else(|| constant(false));
            let next = acc.clone().xor(digit.clone()).xor(c.clone());
            c = and(&mut b, acc.clone(), digit.clone()).xor(and(&mut b, acc.clone().xor(digit), c));
            *acc = next;
        }
        b.assert_zero(c);
        let digit = digits.map(|bit| bit.xor(enabled.clone()).xor(constant(true)));
        let mut ordinal = Vec::new();
        let mut c = constant(false);
        for j in 0..6 {
            let bit = start[j as usize].clone();
            let add = constant(i >> j & 1 != 0);
            ordinal.push(bit.clone().xor(add.clone()).xor(c.clone()));
            c = and(&mut b, bit.clone(), add.clone()).xor(and(&mut b, bit.xor(add), c));
        }
        let context = b.packed_word(
            (0..33)
                .map(|k| Word(3).bits().bit(k))
                .chain(ordinal)
                .chain(digit.clone()),
        );
        let target = b.packed_word(digit.into_iter().chain([constant(true)]));
        b.dynamic_call(
            target,
            &[
                Word(1),
                Word(2),
                context,
                values[2 * i],
                values[2 * i + 1],
                ends[2 * i],
                ends[2 * i + 1],
            ],
        );
    }
    let sum = b.packed_word(sum);
    let digest_bit = |i: usize| {
        if i < 128 {
            Word(4 + (i / 64) as u32).bits().bit((i % 64) as u32)
        } else {
            constant(false)
        }
    };
    let shifted = (0..128)
        .map(|i| {
            let original = digest_bit(i);
            [
                (first.clone(), 14),
                (carry_block.clone(), 16),
                (plain.clone(), 18),
            ]
            .into_iter()
            .fold(original.clone(), |out, (selector, shift)| {
                out.xor(and(
                    &mut b,
                    selector,
                    digest_bit(i + shift).xor(original.clone()),
                ))
            })
        })
        .collect::<Vec<_>>();
    let remaining = [
        b.packed_word(shifted[..64].iter().cloned()),
        b.packed_word(shifted[64..].iter().cloned()),
    ];
    let pending = (0..64)
        .map(|i| {
            and(&mut b, first.clone(), ends[13].bits().bit(i)).xor(and(
                &mut b,
                plain.clone(),
                ends[17].bits().bit(i),
            ))
        })
        .collect::<Vec<_>>();
    let pending = b.packed_word(pending);
    let mut low = Vec::new();
    let mut c = constant(true);
    for i in 0..3 {
        let bit = Word(0).bits().bit(i);
        low.push(bit.clone().xor(c.clone()));
        c = and(&mut b, bit, c);
    }
    low.push(c.clone());
    let next_token = b.packed_word(
        low.into_iter()
            .chain((4..64).map(|i| Word(0).bits().bit(i))),
    );
    let target = b.packed_word(
        (0..4)
            .map(|i| {
                constant(WOTS_BLOCK >> i & 1 != 0).xor(if (WOTS_BLOCK ^ WOTS_DONE) >> i & 1 != 0 {
                    c.clone()
                } else {
                    constant(false)
                })
            })
            .collect::<Vec<_>>(),
    );
    control_call(
        &mut b,
        target.source(),
        [
            next_token,
            Word(1),
            Word(2),
            Word(3),
            remaining[0],
            remaining[1],
            sum,
            pending,
            Word(8),
            Word(9),
        ]
        .into_iter()
        .map(Word::source),
    );
    let formatter = table_word(&mut b, &selectors, FORMATTERS);
    let return_to = table_word(
        &mut b,
        &selectors,
        [FULL, FULL, FULL, FULL, FULL, FULL, FULL, WOTS_DONE],
    );
    control_call(
        &mut b,
        formatter.source(),
        [
            Word(0),
            next_token,
            return_to,
            Word(1),
            Word(2),
            Word(3),
            Word(7),
        ]
        .into_iter()
        .chain(ends)
        .map(Word::source),
    );
    finish_control(b, Locals::WotsBlock { values, ends })
}
fn wots_done() -> (Component, Function) {
    let mut b = Builder::new(WOTS_DONE as u32, 10);
    fixed(&mut b, Word(0), 0, 4, 8);
    zeros(&mut b, Word(4), 0);
    zeros(&mut b, Word(5), 0);
    fixed(&mut b, Word(6), 0, 64, 106);
    let state = words::<25>(&mut b);
    eq(&mut b, state[0], Word(8));
    eq(&mut b, state[1], Word(9));
    let (mut component, function) = finish_control(b, Locals::State { state });
    state_port(&mut component, WOTS_DONE, Word(0), &state);
    (component, function)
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
    let address = hash_header(&mut b, Word(2), 1);
    short_call(
        &mut b,
        [Word(0), Word(1)],
        address,
        [
            Word(3).source(),
            Word(4).source(),
            WordSource::Constant(0),
            WordSource::Constant(0),
            WordSource::Constant(1),
            WordSource::Constant(0),
        ],
        next,
    );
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
    let address = hash_header(&mut b, context, 3);
    short_call(
        &mut b,
        [Word(0), Word(1)],
        address,
        [
            left[0].source(),
            left[1].source(),
            right[0].source(),
            right[1].source(),
            WordSource::Constant(1),
            WordSource::Constant(0),
        ],
        next,
    );
    let target = b.packed_word((0..4).map(|i| {
        constant(PATH >> i & 1 != 0).xor(if (PATH ^ PATH_DONE) >> i & 1 != 0 {
            level[4].clone()
        } else {
            constant(false)
        })
    }));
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

fn formatter(id: usize) -> (Component, Function) {
    // token, next token, return component, pp, context, pending word, endpoints.
    let mut b = Builder::new(id as u32, 25);
    let mut rate = Vec::with_capacity(17);
    match id {
        FIRST => {
            let address = leaf_address(&mut b, Word(5));
            rate.extend([
                Word(3).source(),
                Word(4).source(),
                address.source(),
                WordSource::Constant(0),
            ]);
            rate.extend((7..20).map(|i| Word(i).source()));
        }
        CARRY => {
            rate.push(Word(6).source());
            rate.extend((7..23).map(|i| Word(i).source()));
        }
        PLAIN => rate.extend((7..24).map(|i| Word(i).source())),
        FINISH => {
            rate.extend([Word(6).source(), WordSource::Constant(1)]);
            rate.extend([const { WordSource::Constant(0) }; 14]);
            rate.push(WordSource::Constant(1 << 63));
        }
        _ => unreachable!(),
    }
    // The permutation joins this rate message with the preceding permutation's
    // state. Affine formatters never commit a duplicate copy of that state.
    b.call_sources(
        WordSource::Constant(FULL as u64),
        &[
            &[
                WordSource::Constant(0),
                Word(2).source(),
                Word(0).source(),
                Word(1).source(),
            ],
            rate.as_slice(),
        ]
        .concat(),
    );
    if id == FIRST {
        b.call_sources(
            WordSource::Constant(FULL as u64),
            &[
                [WordSource::Constant(1), Word(0).source()].as_slice(),
                &[const { WordSource::Constant(0) }; 25],
            ]
            .concat(),
        );
    }
    finish_control(b, Locals::None)
}

#[cfg(not(feature = "flock"))]
fn keccak(full: bool) -> (Component, Function) {
    let (id, witness_words, out_word, out_bits) = if full {
        (FULL, 70, 45, 1600)
    } else {
        (SHORT, 11, 9, 128)
    };
    let mut initial = vec![constant(false); 1600];
    if full {
        for lane in 0..25 {
            for i in 0..64 {
                let mut bit = Word(3 + lane).bits().bit(i);
                if lane < 17 {
                    bit = bit.xor(Word(28 + lane).bits().bit(i));
                }
                initial[64 * lane as usize + i as usize] = bit;
            }
        }
    } else {
        initial = short_state(&(0..11).map(WordSource::Witness).collect::<Vec<_>>())
            .iter()
            .flat_map(|word| (0..64).map(move |bit| word.bit(bit)))
            .collect();
    }

    let (left, right) = if full {
        let reply = [
            WordSource::Constant(0),
            Word(0).source(),
            WordSource::Constant(1),
            Word(2).source(),
        ]
        .into_iter()
        .chain((45..70).map(WordSource::Witness))
        .collect();
        let control = [
            WordSource::Constant(0),
            WordSource::Constant(FULL as u64),
            WordSource::Constant(0),
        ]
        .into_iter()
        .chain([Word(0).source(), Word(1).source(), Word(2).source()])
        .chain((28..45).map(WordSource::Witness))
        .collect();
        let state = [
            WordSource::Constant(0),
            WordSource::Constant(FULL as u64),
            WordSource::Constant(1),
            Word(1).source(),
        ]
        .into_iter()
        .chain((3..28).map(WordSource::Witness))
        .collect();
        (vec![reply], vec![control, state])
    } else {
        (
            Vec::new(),
            vec![
                [WordSource::Constant(0), WordSource::Constant(id as u64)]
                    .into_iter()
                    .chain((0..witness_words).map(WordSource::Witness))
                    .collect(),
            ],
        )
    };
    let mut builder = Builder::new(id as u32, witness_words as usize);
    let input = initial
        .chunks(64)
        .map(|bits| builder.packed_word(bits.iter().cloned()))
        .collect::<Vec<_>>();
    let output = words::<25>(&mut builder).to_vec();
    for j in 0..out_bits as usize {
        builder.assert_zero(
            output[j / 64]
                .bits()
                .bit((j % 64) as u32)
                .xor(Word(out_word + (j / 64) as u32).bits().bit((j % 64) as u32)),
        );
    }
    builder.call(
        PERMUTATION as u32,
        &output.iter().chain(&input).copied().collect::<Vec<_>>(),
    );
    let mut built = builder.finish();
    built.component.left.extend(left);
    built.component.right = right;
    (
        built.component,
        Function {
            plan: Some(built.witness),
            locals: Locals::Keccak { input, output },
        },
    )
}

#[cfg(feature = "flock")]
fn keccak(full: bool) -> (Component, Function) {
    let mut component = super::super::keccak_flock::compile().clone();
    let p = |i: usize| WordSource::Witness(super::super::keccak_flock::PARAMETERS[i] as u32);
    if full {
        component.left.push(
            [
                vec![WordSource::Constant(0), p(0), WordSource::Constant(1), p(2)],
                (32..57).map(WordSource::Witness).collect(),
            ]
            .concat(),
        );
        component.right.push(
            [
                vec![
                    WordSource::Constant(0),
                    WordSource::Constant(FULL as u64),
                    WordSource::Constant(0),
                    p(0),
                    p(1),
                    p(2),
                ],
                (3..20).map(p).collect(),
            ]
            .concat(),
        );
        let previous = (0..25)
            .map(|lane| {
                if lane < 17 {
                    WordSource::Affine(
                        (0..64)
                            .map(|bit| {
                                super::super::keccak_flock::input_sources()[lane as usize]
                                    .bit(bit)
                                    .xor(p(3 + lane as usize).bit(bit))
                            })
                            .collect(),
                    )
                } else {
                    super::super::keccak_flock::input_sources()[lane as usize].clone()
                }
            })
            .collect::<Vec<_>>();
        component.right.push(
            [
                vec![
                    WordSource::Constant(0),
                    WordSource::Constant(FULL as u64),
                    WordSource::Constant(1),
                    p(1),
                ],
                previous,
            ]
            .concat(),
        );
    } else {
        component.right.push(
            [
                vec![WordSource::Constant(0), WordSource::Constant(SHORT as u64)],
                (0..9)
                    .map(p)
                    .chain((32..34).map(WordSource::Witness))
                    // An omitted trailing tuple word is zero. This binds
                    // mode=0, so the local relation enforces the formatter.
                    .chain([WordSource::Affine(vec![AffineBit::wire(
                        super::super::keccak_flock::MODE as u32,
                    )])])
                    .collect(),
            ]
            .concat(),
        );
    }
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
    all.extend([wots(), wots_block(), wots_done(), path(false), path(true)]);
    all.extend((FIRST..=FINISH).map(formatter));
    all.extend([keccak(false), keccak(true)]);
    all.push((
        super::super::keccak::callable_component(PERMUTATION as u32),
        Function {
            plan: None,
            locals: Locals::None,
        },
    ));
    let (components, functions) = all.into_iter().unzip();
    (
        Program {
            version: crate::PROTOCOL_VERSION,
            entry: ROOT as u32,
            components,
        },
        functions,
    )
}
