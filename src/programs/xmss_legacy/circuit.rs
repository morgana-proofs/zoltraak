use crate::{literal_id, programs::xmss_dsl::circuit::{self as components, REGISTRY}};
use crate::Program;
use crate::compiler::{ComponentBuilder as Builder, Word};
use crate::description::{AffineBit, Component, WordSource};

pub(super) use super::super::xmss_dsl::layout::*;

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
fn call(b: &mut Builder, target: usize, args: impl IntoIterator<Item = Word>) {
    b.call(target as u32, &args.into_iter().collect::<Vec<_>>());
}

// Control and sponge-state messages use ordinary calls with distinct, constant
// first arguments. Keeping these ports separate lets the state bypass the WOTS
// controller, while its token binds the two messages at the next formatter.
fn finish_control(b: Builder) -> Component {
    let mut component = b.finish().component;
    component.right[0].insert(2, WordSource::Constant(0));
    component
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

fn batch_root() -> Component {
    let mut b = Builder::new(literal_id!(REGISTRY; components::entry) as u32, 1);
    zeros(&mut b, Word(0), 32);
    let done = b.allocate_bits(1);
    let target = b.packed_word([done.bit(0).xor(constant(true)), done.bit(0)]);
    b.call_sources(
        target.source(),
        &[WordSource::Constant(0), Word(0).source()],
    );
    b.finish().component
}
fn batch() -> Component {
    let mut b = Builder::new(literal_id!(REGISTRY; components::batch_next) as u32, 2);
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
    call(&mut b, literal_id!(REGISTRY; components::verify), [Word(0)]);
    b.dynamic_call(target, &[address, remaining]);
    b.finish().component
}
fn batch_done() -> Component {
    let mut b = Builder::new(literal_id!(REGISTRY; components::batch_done) as u32, 2);
    zeros(&mut b, Word(1), 0);
    b.finish().component
}
fn verify() -> Component {
    let mut b = Builder::new(literal_id!(REGISTRY; components::verify) as u32, 1);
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
        WordSource::Constant(literal_id!(REGISTRY; components::wots) as u64),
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
        literal_id!(REGISTRY; components::path),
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
        WordSource::Constant(literal_id!(REGISTRY; components::wots) as u64),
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
        literal_id!(REGISTRY; components::path),
        pp.iter()
            .copied()
            .chain([top])
            .chain(top_leaf)
            .chain(public_key[..2].iter().copied()),
    );
    b.finish().component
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
    b.call_sources(WordSource::Constant(literal_id!(REGISTRY; components::sponge_short) as u64), &args);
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
fn wots() -> Component {
    // claim address, pp, context, four message words, expected leaf.
    let mut b = Builder::new(literal_id!(REGISTRY; components::wots) as u32, 10);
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
        WordSource::Constant(literal_id!(REGISTRY; components::wots_block) as u64),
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
    b.finish().component
}
fn table_bit(selectors: &[AffineBit; 8], values: [usize; 8], bit: u32) -> AffineBit {
    selectors
        .iter()
        .zip(values)
        .filter(|(_, value)| (*value as u64 >> bit) & 1 != 0)
        .fold(constant(false), |out, (selector, _)| {
            out.xor(selector.clone())
        })
}
fn table_word(b: &mut Builder, selectors: &[AffineBit; 8], values: [usize; 8]) -> Word {
    b.packed_word((0..64).map(|i| table_bit(selectors, values, i)))
}

// Check an unsigned byte addition to a two-bit digit, including the final
// carry. The carry into each column is a linear form in the three words.
fn check_digit_sum(
    b: &mut Builder,
    prev: [AffineBit; 8],
    digit: [AffineBit; 2],
    sum: [AffineBit; 8],
) {
    let d = |i: usize| digit.get(i).cloned().unwrap_or_default();
    let carry = |i: usize| prev[i].clone().xor(d(i)).xor(sum[i].clone());
    b.assert_zero(carry(0));
    for (i, a) in prev.iter().enumerate() {
        let cin = carry(i);
        let cout = if i < 7 { carry(i + 1) } else { constant(false) };
        if i < 2 {
            // majority(a, b, c) = (a + c)(b + c) + c over F2.
            b.assert_product_eq(
                a.clone().xor(cin.clone()),
                d(i).xor(cin.clone()),
                cout.xor(cin),
            );
        } else {
            b.assert_product_eq(a.clone(), cin, cout);
        }
    }
}
fn wots_block() -> Component {
    // token, pp, context, remaining digest, checksum, pending rate word, leaf.
    let mut b = Builder::new(literal_id!(REGISTRY; components::wots_block) as u32, 10);
    fixed(&mut b, Word(0), 3, 1, 0);
    zeros(&mut b, Word(6), 8);
    let values = words::<18>(&mut b);
    let ends = words::<18>(&mut b);

    // One selector per block, followed in the same word by nine two-bit
    // digits. Disabled slots contribute zero to the checksum and call chain_3.
    let flags = b.allocate_word();
    let selectors = std::array::from_fn(|i| flags.bits().bit(i as u32));
    b.assert_zero(
        selectors
            .iter()
            .cloned()
            .fold(constant(true), AffineBit::xor),
    );
    for (block, selector) in selectors.iter().enumerate() {
        for i in 0..3 {
            b.assert_product_zero(
                selector.clone(),
                Word(0).bits().bit(i).xor(constant((block >> i) & 1 != 0)),
            );
        }
    }
    zeros(&mut b, flags, 26);
    let prefixes = b.allocate_word(); // eight successive byte checksums
    let sum = b.allocate_word(); // ninth checksum, passed to the next block
    zeros(&mut b, sum, 8);
    let mut prev = std::array::from_fn(|i| Word(6).bits().bit(i as u32));
    for i in 0..9 {
        let enabled = table_bit(&selectors, CHAIN_COUNTS.map(|n| usize::from(i < n)), 0);
        let digits = std::array::from_fn(|j| {
            let k = (2 * i + j) as u32;
            let bit = flags.bits().bit(8 + k);
            b.assert_product_eq(enabled.clone(), Word(4).bits().bit(k), bit.clone());
            bit
        });
        let next = std::array::from_fn(|j| {
            if i < 8 {
                prefixes.bits().bit((8 * i + j) as u32)
            } else {
                sum.bits().bit(j as u32)
            }
        });
        check_digit_sum(&mut b, prev, digits.clone(), next.clone());
        prev = next;
        let position = digits.map(|d| d.xor(enabled.clone()).xor(constant(true)));
        let ordinal = CHAIN_STARTS.map(|start| start + i);
        let context = b.packed_word(
            (0..33)
                .map(|k| Word(3).bits().bit(k))
                .chain((0..6).map(|k| table_bit(&selectors, ordinal, k)))
                .chain(position.clone()),
        );
        let target = b.packed_word(position.into_iter().chain([constant(true)]));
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

    let remaining = words::<2>(&mut b);
    let pending = b.allocate_word();
    let first = selectors[0].clone();
    let carry = selectors[1]
        .clone()
        .xor(selectors[3].clone())
        .xor(selectors[5].clone());
    let plain = selectors[2]
        .clone()
        .xor(selectors[4].clone())
        .xor(selectors[6].clone());
    let last = selectors[7].clone();
    for (selector, shift) in [
        (first.clone(), 14),
        (carry.clone(), 16),
        (plain.clone(), 18),
        (last.clone(), 0),
    ] {
        for i in 0..128 {
            let j = i + shift;
            let source = if j < 128 {
                Word(4 + j / 64).bits().bit(j % 64)
            } else {
                constant(false)
            };
            b.assert_product_zero(
                selector.clone(),
                remaining[(i / 64) as usize].bits().bit(i % 64).xor(source),
            );
        }
    }
    for (selector, source) in [
        (first, ends[13].source()),
        (plain, ends[17].source()),
        (carry.xor(last), WordSource::Constant(0)),
    ] {
        for i in 0..64 {
            b.assert_product_zero(
                selector.clone(),
                pending.bits().bit(i).xor(source.bit(i as usize)),
            );
        }
    }
    let next_blocks = std::array::from_fn(|block| block + 1);
    let next_token = b.packed_word(
        (0..4)
            .map(|i| table_bit(&selectors, next_blocks, i))
            .chain((4..64).map(|i| Word(0).bits().bit(i))),
    );
    let target = table_word(&mut b, &selectors, std::array::from_fn(block_successor));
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
    let return_to = table_word(&mut b, &selectors, std::array::from_fn(sponge_return));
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
    finish_control(b)
}
fn wots_done() -> Component {
    let mut b = Builder::new(literal_id!(REGISTRY; components::wots_done) as u32, 10);
    fixed(&mut b, Word(0), 0, 4, 8);
    zeros(&mut b, Word(4), 0);
    zeros(&mut b, Word(5), 0);
    fixed(&mut b, Word(6), 0, 64, 106);
    let state = words::<25>(&mut b);
    eq(&mut b, state[0], Word(8));
    eq(&mut b, state[1], Word(9));
    let mut component = finish_control(b);
    state_port(&mut component, literal_id!(REGISTRY; components::wots_done), Word(0), &state);
    component
}

fn chain(position: usize) -> Component {
    let mut b = Builder::new((literal_id!(REGISTRY; components::chain_0) + position) as u32, 7);
    fixed(&mut b, Word(2), 39, 2, position as u64);
    zeros(&mut b, Word(2), 41);
    if position == 3 {
        eq(&mut b, Word(3), Word(5));
        eq(&mut b, Word(4), Word(6));
        return b.finish().component;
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
        literal_id!(REGISTRY; components::chain_0) + position + 1,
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
    b.finish().component
}

fn path(done: bool) -> Component {
    let mut b = Builder::new(if done { literal_id!(REGISTRY; components::path_done) } else { literal_id!(REGISTRY; components::path) } as u32, 7);
    zeros(&mut b, Word(2), 38);
    if done {
        fixed(&mut b, Word(2), 33, 5, 16);
        eq(&mut b, Word(3), Word(5));
        eq(&mut b, Word(4), Word(6));
        return b.finish().component;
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
        constant(literal_id!(REGISTRY; components::path) >> i & 1 != 0).xor(if (literal_id!(REGISTRY; components::path) ^ literal_id!(REGISTRY; components::path_done)) >> i & 1 != 0 {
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
    b.finish().component
}

fn formatter(id: usize) -> Component {
    // token, next token, return component, pp, context, pending word, endpoints.
    let mut b = Builder::new(id as u32, 25);
    let mut rate = Vec::with_capacity(17);
    match id {
        id if id == literal_id!(REGISTRY; components::leaf_first) => {
            let address = leaf_address(&mut b, Word(5));
            rate.extend([
                Word(3).source(),
                Word(4).source(),
                address.source(),
                WordSource::Constant(0),
            ]);
            rate.extend((7..20).map(|i| Word(i).source()));
        }
        id if id == literal_id!(REGISTRY; components::leaf_carry) => {
            rate.push(Word(6).source());
            rate.extend((7..23).map(|i| Word(i).source()));
        }
        id if id == literal_id!(REGISTRY; components::leaf_plain) => rate.extend((7..24).map(|i| Word(i).source())),
        id if id == literal_id!(REGISTRY; components::leaf_finish) => {
            rate.extend([Word(6).source(), WordSource::Constant(1)]);
            rate.extend([const { WordSource::Constant(0) }; 14]);
            rate.push(WordSource::Constant(1 << 63));
        }
        _ => unreachable!(),
    }
    // The permutation joins this rate message with the preceding permutation's
    // state. Affine formatters never commit a duplicate copy of that state.
    b.call_sources(
        WordSource::Constant(literal_id!(REGISTRY; components::sponge_full) as u64),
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
    if id == literal_id!(REGISTRY; components::leaf_first) {
        b.call_sources(
            WordSource::Constant(literal_id!(REGISTRY; components::sponge_full) as u64),
            &[
                [WordSource::Constant(1), Word(0).source()].as_slice(),
                &[const { WordSource::Constant(0) }; 25],
            ]
            .concat(),
        );
    }
    finish_control(b)
}

fn sponge(full: bool) -> Component {
    let (id, out_word) = if full { (literal_id!(REGISTRY; components::sponge_full), 45) } else { (literal_id!(REGISTRY; components::sponge_short), 9) };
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
        for (word, lane) in [0, 1, 2, 4, 5, 6, 7, 8, 9].into_iter().enumerate() {
            if lane == 2 {
                continue;
            }
            for i in 0..64 {
                initial[64 * lane + i] = Word(word as u32).bits().bit(i as u32);
            }
        }
        let header = Word(2).bits();
        for i in 0..37 {
            initial[2 * 64 + i] = header.bit(i as u32);
        }
        for i in 55..63 {
            initial[2 * 64 + i] = header.bit(i as u32 - 18);
        }
        for i in 0..6 {
            initial[6 * 64 + i] = initial[6 * 64 + i].clone().xor(header.bit(45 + i as u32));
        }
        initial[10 * 64] = header.bit(51);
        initial[16 * 64 + 63] = constant(true);
    }
    let (mut left, right) = if full {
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
            WordSource::Constant(literal_id!(REGISTRY; components::sponge_full) as u64),
            WordSource::Constant(0),
        ]
        .into_iter()
        .chain([Word(0).source(), Word(1).source(), Word(2).source()])
        .chain((28..45).map(WordSource::Witness))
        .collect();
        let state = [
            WordSource::Constant(0),
            WordSource::Constant(literal_id!(REGISTRY; components::sponge_full) as u64),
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
                    .chain((0..11).map(WordSource::Witness))
                    .collect(),
            ],
        )
    };
    let input = initial
        .chunks_exact(64)
        .map(|bits| WordSource::Affine(bits.to_vec()));
    left.push(
        [
            WordSource::Constant(0),
            WordSource::Constant(literal_id!(REGISTRY; components::keccak_f) as u64),
        ]
        .into_iter()
        .chain(input)
        .chain((out_word..out_word + 25).map(WordSource::Witness))
        .collect(),
    );
    Component {
        witness_words: out_word + 25,
        relation: crate::description::Relation::R1cs {
            constraints: Default::default(),
        },
        left,
        right,
    }
}

pub(super) fn build() -> Program {
    let mut components = vec![
        (literal_id!(REGISTRY; components::entry), batch_root()),
        (literal_id!(REGISTRY; components::batch_next), batch()),
        (literal_id!(REGISTRY; components::batch_done), batch_done()),
        (literal_id!(REGISTRY; components::verify), verify()),
        (literal_id!(REGISTRY; components::wots), wots()),
        (literal_id!(REGISTRY; components::wots_block), wots_block()),
        (literal_id!(REGISTRY; components::wots_done), wots_done()),
        (literal_id!(REGISTRY; components::path), path(false)),
        (literal_id!(REGISTRY; components::path_done), path(true)),
        (literal_id!(REGISTRY; components::sponge_short), sponge(false)),
        (literal_id!(REGISTRY; components::sponge_full), sponge(true)),
        (literal_id!(REGISTRY; components::keccak_f), crate::programs::keccak::callable_permutation(literal_id!(REGISTRY; components::keccak_f))),
    ];
    components.extend((0..4).map(|position| (literal_id!(REGISTRY; components::chain_0) + position, chain(position))));
    components.extend([literal_id!(REGISTRY; components::leaf_first), literal_id!(REGISTRY; components::leaf_carry), literal_id!(REGISTRY; components::leaf_plain), literal_id!(REGISTRY; components::leaf_finish)].map(|id| (id, formatter(id))));
    components.sort_unstable_by_key(|(id, _)| *id);
    Program {
        version: crate::PROTOCOL_VERSION,
        entry: literal_id!(REGISTRY; components::entry) as u32,
        components: components.into_iter().map(|(_, component)| component).collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn byte_checksum_accepts_exactly_the_nonoverflowing_sum() {
        let mut b = Builder::new(0, 3);
        check_digit_sum(
            &mut b,
            std::array::from_fn(|i| Word(0).bits().bit(i as u32)),
            std::array::from_fn(|i| Word(1).bits().bit(i as u32)),
            std::array::from_fn(|i| Word(2).bits().bit(i as u32)),
        );
        let component = b.finish().component;
        let layer = component.local_r1cs().unwrap();
        let [a, b, c] =
            [&layer.left, &layer.right, &layer.add].map(|rows| WordSource::Affine(rows.clone()));
        for prev in 0..=255 {
            for digit in 0..=3 {
                for sum in 0..=255 {
                    let frame = [prev, digit, sum];
                    assert_eq!(
                        a.evaluate(&frame) & b.evaluate(&frame) == c.evaluate(&frame),
                        prev + digit == sum,
                        "{prev} + {digit} = {sum}"
                    );
                }
            }
        }
    }
}
