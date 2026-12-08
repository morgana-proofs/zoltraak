use crate::{id, literal_id};
use super::layout::{CHAIN_COUNTS, CHAIN_STARTS, SINGLE_COUNTS};
use crate::dsl::{
    Definition, Program,
    typed::{NativeDefinition, Target},
    typed::{Bit, ComponentBuilder, Config, Scope as Builder, Selector, Word, component, lower_with},
};

// Full sponge states travel directly between rate blocks. Only the token and
// rate travel through the WOTS control and formatting components.
const STATE: u64 = u64::from_le_bytes(*b"XMSSstat");

crate::component_registry!(CHAINS: [
    chain_0 = 4,
    chain_1 = 5,
    chain_2 = 6,
    chain_3 = 7,
]);

crate::component_registry!(pub REGISTRY: [
    entry as verify_batch = 0,
    batch_next = 1,
    batch_done = 2,
    verify as verify_signature = 3,
    ...CHAINS,
    wots as wots_root,
    wots_block,
    wots_done,
    path as path_next,
    path_done,
    leaf_first,
    leaf_carry,
    leaf_plain,
    leaf_finish,
    sponge_short,
    sponge_full,
    keccak_f,
]);
pub const ENTRY: &str = entry::ID;

fn literal<'scope>(n: usize) -> Word<'scope> {
    Word::constant(n as u64)
}
fn inputs<'scope, const N: usize>(b: &mut Builder<'scope>) -> [Word<'scope>; N] {
    b.input_words()
}
fn advise<'scope, const N: usize>(b: &mut Builder<'scope>, site: &'static str, args: &[Word<'scope>]) -> [Word<'scope>; N] {
    b.advice_words(site, args)
}
fn invoke<'scope, const N: usize>(b: &mut Builder<'scope>, target: Word<'scope>, args: &[Word<'scope>]) -> [Word<'scope>; N] {
    b.call(&target, args)
}
fn xor<'scope>(b: &mut Builder<'scope>, a: Word<'scope>, c: Word<'scope>) -> Word<'scope> {
    b.xor_words([&a], [&c])[0]
}
fn and<'scope>(b: &mut Builder<'scope>, a: Word<'scope>, c: Word<'scope>) -> Word<'scope> {
    b.and_words([&a], [&c])[0]
}
fn slice<'scope>(b: &mut Builder<'scope>, word: Word<'scope>, first: u8, width: u8) -> Word<'scope> {
    b.slice_words([&word], first, width)[0]
}
fn rotate_left<'scope>(b: &mut Builder<'scope>, word: Word<'scope>, amount: u32) -> Word<'scope> {
    b.rotate_words_left([&word], amount)[0]
}
fn mask_word<'scope>(b: &mut Builder<'scope>, bit: Bit<'scope>, word: Word<'scope>) -> Word<'scope> {
    b.mask_words([&bit], [&word])[0]
}
fn add32<'scope>(b: &mut Builder<'scope>, a: Word<'scope>, c: Word<'scope>) -> Word<'scope> {
    b.add_words32([&a], [&c])[0]
}
fn assert_unsigned<'scope>(b: &mut Builder<'scope>, word: Word<'scope>, width: u8) {
    b.assert_words_unsigned([&word], width);
}
fn assert_add<'scope>(b: &mut Builder<'scope>, a: Word<'scope>, c: Word<'scope>, sum: Word<'scope>, width: u8) {
    b.assert_word_sums([&a], [&c], [&sum], width);
}
fn lookup<'scope>(b: &mut Builder<'scope>, selector: Selector<'scope>, table: &[u64]) -> Word<'scope> {
    b.lookup_words([&selector], table)[0]
}
fn send<'scope>(b: &mut Builder<'scope>, tag: u64, args: &[Word<'scope>]) {
    b.send_tagged(tag, &args.iter().collect::<Vec<_>>());
}
fn receive_port<'scope>(b: &mut Builder<'scope>, tag: u64, args: &[Word<'scope>]) {
    b.receive_tagged(tag, &args.iter().collect::<Vec<_>>());
}

fn eq<'scope>(b: &mut Builder<'scope>, a: Word<'scope>, c: Word<'scope>) {
    let d = xor(b, a, c);
    assert_unsigned(b, d, 0);
}
fn gated_eq<'scope>(b: &mut Builder<'scope>, flag: Bit<'scope>, a: Word<'scope>, c: Word<'scope>) {
    let d = xor(b, a, c);
    for i in 0..64 {
        b.assert_bit_products([&flag], [&d.bit(i)], [&Word::constant(0).bit(0)]);
    }
}
fn select<'scope>(b: &mut Builder<'scope>, flag: Bit<'scope>, yes: Word<'scope>, no: Word<'scope>) -> Word<'scope> {
    let d = xor(b, yes, no);
    let v = mask_word(b, flag, d);
    xor(b, no, v)
}
fn field<'scope>(b: &mut Builder<'scope>, w: Word<'scope>, from: u8, n: u8, to: u8) -> Word<'scope> {
    let v = slice(b, w, from, n);
    rotate_left(b, v, to.into())
}
fn header<'scope>(b: &mut Builder<'scope>, ctx: Word<'scope>, kind: u64, single: bool) -> Word<'scope> {
    let epoch = slice(b, ctx, 0, 32);
    let layer = field(b, ctx, 32, 1, 37);
    let base = xor(b, epoch, Word::constant(kind << 38));
    let base = xor(b, base, layer);
    match kind {
        1 => {
            let ordinal = field(b, ctx, 33, 6, 45);
            let position = field(b, ctx, 39, 2, 43);
            let v = xor(b, base, ordinal);
            xor(b, v, position)
        }
        3 => {
            let level = field(b, ctx, 33, if single { 6 } else { 5 }, 32);
            xor(b, base, level)
        }
        12 => {
            let level = field(b, ctx, 32, 1, 51);
            let pad = xor(b, level, Word::constant(1 << 51));
            xor(b, base, pad)
        }
        _ => unreachable!(),
    }
}
fn short<'scope>(b: &mut Builder<'scope>, pp: &[Word<'scope>], h: Word<'scope>, lanes: [Word<'scope>; 6]) -> [Word<'scope>; 2] {
    invoke(b, id!(sponge_short), &[pp, &[h], &lanes].concat())
}
fn batch_target<'scope, B: ComponentBuilder<'scope, 64, Config>>(
    b: &mut B,
    count: B::WordCell,
) -> B::WordCell {
    let [done] = b.advice_words("batch end", &[count]);
    b.assert_words_unsigned([&done], 1);
    let done = b.word_bit(&done, 0);
    let finished = id!(batch_done);
    let next = id!(batch_next);
    let [difference] = b.xor_words([&finished], [&next]);
    let [selected] = b.mask_words([&done], [&difference]);
    b.xor_words([&next], [&selected])[0]
}

#[component(inputs = 1)]
pub(in crate::programs) fn entry<'scope>(
    b: &mut impl ComponentBuilder<'scope, 64, Config>,
) {
    let [n] = b.input_words();
    b.assert_words_unsigned([&n], 32);
    let target = batch_target(b, n);
    let [zero] = b.constant_words([0]);
    b.call::<0>(&target, &[zero, n]);
    b.receive(&[]);
}

#[component(inputs = 2)]
pub(in crate::programs) fn batch_next<'scope>(
    b: &mut impl ComponentBuilder<'scope, 64, Config>,
) {
    batch(b, false);
}

#[component(inputs = 2)]
pub(in crate::programs) fn batch_done<'scope>(
    b: &mut impl ComponentBuilder<'scope, 64, Config>,
) {
    batch(b, true);
}

fn batch<'scope>(b: &mut impl ComponentBuilder<'scope, 64, Config>, done: bool) {
    let [addr, count] = b.input_words();
    if done {
        b.assert_words_unsigned([&count], 0);
    } else {
        let [left] = b.advice_words("remaining", &[count]);
        let [one] = b.constant_words([1]);
        b.assert_word_sums([&left], [&one], [&count], 32);
        let [next] = b.add_words32([&addr], [&one]);
        let target = batch_target(b, left);
        b.call::<0>(&id!(verify), &[addr]);
        b.call::<0>(&target, &[next, left]);
    }
    b.receive(&[]);
}

#[component]
pub(in crate::programs) fn verify(single: bool) -> Definition {
    lower_with(1, |b| {
        let [addr] = inputs(b);
        let pubrow: [Word; 8] = advise(b, "public row", &[addr]);
        receive_port(b, 2, &[&[addr][..], &pubrow].concat());
        let [index] = advise(b, "leaf index", &[]);
        assert_unsigned(b, index, 32);
        if single {
            let pp = &pubrow[2..4];
            let leaf = invoke::<2>(
                b,
                id!(wots),
                &[&[addr][..], pp, &[index], &pubrow[4..]].concat(),
            );
            b.assert_call(&id!(path), &[pp, &[index], &leaf].concat(), &pubrow[..2]);
            return b.receive(&[]);
        }
        let top_epoch = slice(b, index, 16, 16);
        let top = xor(b, top_epoch, Word::constant(1 << 32));
        let pp = &pubrow[2..4];
        let mut message: [Word; 4] = pubrow[4..].try_into().unwrap();
        for (level, context) in [index, top].into_iter().enumerate() {
            let leaf = invoke::<2>(
                b,
                id!(wots),
                &[&[addr][..], pp, &[context], &message].concat(),
            );
            let args = [pp, &[context], &leaf].concat();
            if level == 0 {
                let root = invoke::<2>(b, id!(path), &args);
                message = [root[0], root[1], Word::constant(0), Word::constant(0)];
            } else {
                b.assert_call(&id!(path), &args, &pubrow[..2]);
            }
        }
        b.receive(&[])
    }).expect("valid XMSS verify definition")
}
// Chain dispatch XORs the base ID with the two-bit chain position.
#[component]
pub(in crate::programs) fn chain_0(single: bool) -> Definition {
    chain(0, single)
}

#[component]
pub(in crate::programs) fn chain_1(single: bool) -> Definition {
    chain(1, single)
}

#[component]
pub(in crate::programs) fn chain_2(single: bool) -> Definition {
    chain(2, single)
}

#[component]
pub(in crate::programs) fn chain_3(single: bool) -> Definition {
    chain(3, single)
}

fn chain(position: usize, single: bool) -> Definition {
    lower_with(5, |b| {
        let [pp0, pp1, ctx, x, y] = inputs(b);
        assert_unsigned(b, ctx, 41);
        let pos = slice(b, ctx, 39, 2);
        eq(b, pos, literal(position));
        if position == 3 {
            return b.receive(&[x, y]);
        }
        let h = header(b, ctx, 1, single);
        let value = short(b, &[pp0, pp1], h, [x, y, Word::constant(0), Word::constant(0), Word::constant(1), Word::constant(0)]);
        let low = slice(b, ctx, 0, 39);
        let next = xor(b, low, Word::constant(((position + 1) as u64) << 39));
        let end = invoke::<2>(
            b,
            literal(literal_id!(linked chain_0) + position + 1),
            &[pp0, pp1, next, value[0], value[1]],
        );
        b.receive(&end)
    }).expect("valid XMSS chain definition")
}
#[component]
pub(in crate::programs) fn wots(single: bool) -> Definition {
    lower_with(8, |b| {
        let [addr, pp0, pp1, ctx, m0, m1, m2, m3] = inputs(b);
        assert_unsigned(b, addr, 32);
        assert_unsigned(b, ctx, if single { 32 } else { 33 });
        let [r0, r1] = advise(b, "randomizer", &[ctx]);
        let layer = ctx.bit(32);
        let lanes = if single {
            [m0, m1, m2, m3, r0, r1]
        } else {
            [
                m0,
                m1,
                select(b, layer, r0, m2),
                select(b, layer, r1, m3),
                select(b, layer, Word::constant(1), r0),
                select(b, layer, Word::constant(0), r1),
            ]
        };
        let h = header(b, ctx, 12, single);
        let digest = short(b, &[pp0, pp1], h, lanes);
        if !single {
            assert_unsigned(b, digest[1], 52);
        }
        let addr = rotate_left(b, addr, 5);
        let layer = field(b, ctx, 32, 1, 4);
        let token = xor(b, addr, layer);
        let leaf = invoke::<2>(
            b,
            id!(wots_block),
            &[token, pp0, pp1, ctx, digest[0], digest[1], Word::constant(0), Word::constant(0)],
        );
        b.receive(&leaf)
    }).expect("valid XMSS wots definition")
}
#[component]
pub(in crate::programs) fn wots_block(single: bool) -> Definition {
    lower_with(8, |b| {
        let [token, pp0, pp1, ctx, lo, hi, in_sum, pending] = inputs(b);
        b.assert_bits_equal(&[token.bit(3)], &[Word::constant(0).bit(0)]);
        let block = slice(b, token, 0, 3);
        let [sel] = b.decode_words([&block], 3);
        let counts = if single { SINGLE_COUNTS } else { CHAIN_COUNTS };
        let mask = lookup(b, sel, &counts.map(|n| (1u64 << (2 * n)) - 1));
        let digits = and(b, lo, mask);
        let disabled = xor(b, mask, Word::constant((1 << 18) - 1));
        let positions = xor(b, digits, disabled);
        let starts: [Word; 18] = advise(b, "chain values", &[ctx, block]);
        let [prefixes, sum] = advise(b, "checksum bytes", &[digits, in_sum]);
        let mut prev = in_sum;
        let mut ends = Vec::with_capacity(18);
        for (i, start) in starts.as_chunks::<2>().0.iter().enumerate() {
            let digit = slice(b, digits, (2 * i) as u8, 2);
            let next = if i < 8 {
                slice(b, prefixes, (8 * i) as u8, 8)
            } else {
                sum
            };
            assert_add(b, prev, digit, next, 8);
            prev = next;
            let pos = slice(b, positions, (2 * i) as u8, 2);
            let ordinal = lookup(b, sel, &CHAIN_STARTS.map(|n| (((n + i) & 63) as u64) << 33));
            let position = rotate_left(b, pos, 39);
            let c = xor(b, ctx, ordinal);
            let c = xor(b, c, position);
            let target = xor(b, pos, id!(chain_0));
            ends.extend(invoke::<2>(
                b,
                target,
                &[pp0, pp1, c, start[0], start[1]],
            ));
        }
        let shift = lookup(b, sel, &counts.map(|n| 2 * n as u64));
        let [next_lo, next_hi] = advise(b, "shift digest", &[lo, hi, shift]);
        for n in [if single { 12u8 } else { 0 }, 14, 16, 18] {
            let active = lookup(b, sel, &counts.map(|k| u64::from(2 * k == n as usize)))
                .bit(0);
            let low = slice(b, lo, n, 64 - n);
            let high = if n == 0 {
                Word::constant(0)
            } else {
                field(b, hi, 0, n, 64 - n)
            };
            let expected = xor(b, low, high);
            let upper = slice(b, hi, n, 64 - n);
            gated_eq(b, active, next_lo, expected);
            gated_eq(b, active, next_hi, upper);
        }
        let first = lookup(b, sel, &[1, 0, 0, 0, 0, 0, 0, 0]).bit(0);
        let plain = lookup(b, sel, &[0, 0, 1, 0, 1, 0, 1, 0]).bit(0);
        let first = mask_word(b, first, ends[13]);
        let plain = mask_word(b, plain, ends[17]);
        let next_pending = xor(b, first, plain);
        let upper = and(b, token, Word::constant(!15));
        let next_block = lookup(b, sel, &[1, 2, 3, 4, 5, 6, 7, 8]);
        let next_token = xor(b, upper, next_block);
        let [first, carry, plain, finish] = [
            literal_id!(linked leaf_first),
            literal_id!(linked leaf_carry),
            literal_id!(linked leaf_plain),
            literal_id!(linked leaf_finish),
        ].map(|id| id as u64);
        let formatter = lookup(b, sel, &[first, carry, plain, carry, plain, carry, plain, finish]);
        let done = literal_id!(linked wots_done) as u64;
        let mut returns = [literal_id!(linked sponge_full) as u64; 8];
        returns[7] = done;
        let return_to = lookup(b, sel, &returns);
        invoke::<0>(
            b,
            formatter,
            &[
                &[token, next_token, return_to, pp0, pp1, ctx, pending][..],
                &ends,
            ]
            .concat(),
        );
        let mut successors = [literal_id!(linked wots_block) as u64; 8];
        successors[7] = done;
        let target = lookup(b, sel, &successors);
        let leaf = invoke::<2>(
            b,
            target,
            &[
                next_token,
                pp0,
                pp1,
                ctx,
                next_lo,
                next_hi,
                sum,
                next_pending,
            ],
        );
        b.receive(&leaf)
    }).expect("valid XMSS wots_block definition")
}
#[component]
pub(in crate::programs) fn wots_done(single: bool) -> Definition {
    lower_with(8, |b| {
        let [token, _, _, _, lo, hi, sum, _] = inputs(b);
        let block = slice(b, token, 0, 4);
        eq(b, block, literal(8));
        eq(b, lo, Word::constant(0));
        eq(b, hi, Word::constant(0));
        eq(b, sum, literal(if single { 133 } else { 106 }));
        let state: [Word; 25] = advise(b, "sponge state", &[token]);
        receive_port(b, STATE, &[&[id!(wots_done), token][..], &state].concat());
        b.receive(&state[..2])
    }).expect("valid XMSS wots_done definition")
}
#[component]
pub(in crate::programs) fn path(single: bool) -> Definition {
    path_step(false, single)
}

#[component]
pub(in crate::programs) fn path_done(single: bool) -> Definition {
    path_step(true, single)
}

fn path_step(done: bool, single: bool) -> Definition {
    lower_with(5, |b| {
        let [pp0, pp1, ctx, x, y] = inputs(b);
        let height_bit = if single { 5 } else { 4 };
        assert_unsigned(b, ctx, 33 + height_bit + u8::from(done));
        let level = slice(b, ctx, 33, height_bit + 1);
        if done {
            eq(b, level, literal(1 << height_bit));
            return b.receive(&[x, y]);
        }
        let sib: [Word; 2] = advise(b, "sibling", &[ctx]);
        let mut left = [x, y];
        let mut right = sib;
        for i in 0..2 {
            let diff = xor(b, left[i], right[i]);
            let mask = mask_word(b, ctx.bit(0), diff);
            left[i] = xor(b, left[i], mask);
            right[i] = xor(b, right[i], mask);
        }
        let level = add32(b, level, Word::constant(1));
        assert_unsigned(b, level, height_bit + 1);
        let epoch = slice(b, ctx, 1, 31);
        let layer = field(b, ctx, 32, 1, 32);
        let next = xor(b, epoch, layer);
        let level_bits = rotate_left(b, level, 33);
        let next = xor(b, next, level_bits);
        let h = header(b, next, 3, single);
        let v = short(
            b,
            &[pp0, pp1],
            h,
            [left[0], left[1], right[0], right[1], Word::constant(1), Word::constant(0)],
        );
        let target = select(b, level.bit(height_bit), id!(path_done), id!(path));
        let root = invoke::<2>(b, target, &[pp0, pp1, next, v[0], v[1]]);
        b.receive(&root)
    }).expect("valid XMSS path definition")
}
#[component]
pub(in crate::programs) fn leaf_first(single: bool) -> Definition {
    formatter(Formatter::First, single)
}

#[component]
pub(in crate::programs) fn leaf_carry(single: bool) -> Definition {
    formatter(Formatter::Carry, single)
}

#[component]
pub(in crate::programs) fn leaf_plain(single: bool) -> Definition {
    formatter(Formatter::Plain, single)
}

#[component]
pub(in crate::programs) fn leaf_finish(single: bool) -> Definition {
    formatter(Formatter::Finish, single)
}

enum Formatter {
    First,
    Carry,
    Plain,
    Finish,
}

fn formatter(kind: Formatter, single: bool) -> Definition {
    lower_with(25, |b| {
        let w: [Word; 25] = inputs(b);
        let mut rate = [Word::constant(0); 17];
        match kind {
            Formatter::First => {
                let epoch = slice(b, w[5], 0, 32);
                let layer = field(b, w[5], 32, 1, 55);
                let address = xor(b, epoch, layer);
                rate[..3].copy_from_slice(&[w[3], w[4], xor(b, address, Word::constant(2 << 56))]);
                rate[4..].copy_from_slice(&w[7..20]);
                send(b, STATE, &[&[id!(sponge_full), w[0]][..], &[Word::constant(0); 25]].concat());
            }
            Formatter::Carry => {
                rate[0] = w[6];
                rate[1..].copy_from_slice(&w[7..23]);
            }
            Formatter::Plain => rate.copy_from_slice(&w[7..24]),
            Formatter::Finish => {
                rate[0] = w[6];
                if single {
                    rate[1..13].copy_from_slice(&w[7..19]);
                    rate[13] = Word::constant(1);
                } else {
                    rate[1] = Word::constant(1);
                }
                rate[16] = Word::constant(1 << 63);
            }
        }
        invoke::<0>(b, id!(sponge_full), &[&[w[2], w[0], w[1]][..], &rate].concat());
        b.receive(&[])
    }).expect("valid XMSS formatter definition")
}
#[component]
pub(in crate::programs) fn sponge_short(single: bool) -> Definition {
    lower_with(9, |b| {
        let w: [Word; 9] = inputs(b);
        let mut lanes = [Word::constant(0); 25];
        lanes[..2].copy_from_slice(&w[..2]);
        let lo = slice(b, w[2], 0, if single { 38 } else { 37 });
        let hi = if single {
            field(b, w[2], 38, 7, 56)
        } else {
            field(b, w[2], 37, 8, 55)
        };
        lanes[2] = xor(b, lo, hi);
        lanes[4..10].copy_from_slice(&w[3..]);
        let ordinal = slice(b, w[2], 45, 6);
        lanes[6] = xor(b, lanes[6], ordinal);
        lanes[10] = slice(b, w[2], 51, 1);
        lanes[16] = Word::constant(1 << 63);
        let out = invoke::<25>(b, id!(keccak_f), &lanes);
        b.receive(&out[..2])
    }).expect("valid XMSS sponge_short definition")
}
#[component]
pub(in crate::programs) fn sponge_full(_single: bool) -> Definition {
    lower_with(20, |b| {
        let w: [Word; 20] = inputs(b);
        let state: [Word; 25] = advise(b, "sponge state", &[w[1]]);
        receive_port(b, STATE, &[&[id!(sponge_full), w[1]][..], &state].concat());
        let mut input = state;
        for (v, &rate) in input.iter_mut().zip(&w[3..]) {
            *v = xor(b, *v, rate);
        }
        let out = invoke::<25>(b, id!(keccak_f), &input);
        send(b, STATE, &[&[w[0], w[2]][..], &out].concat());
        b.receive(&[])
    }).expect("valid XMSS sponge_full definition")
}

#[component]
pub(in crate::programs) fn keccak_f(_single: bool) -> NativeDefinition {
    NativeDefinition::from_relation(
        crate::description::Relation::Keccak,
        25..50,
        0..25,
        crate::native_witness!(zoltraak_witness_runtime::keccak_f_frame),
    )
}

pub(super) fn build(single: bool) -> crate::Result<Program> {
    build_target(single, REGISTRY.target(ENTRY))
}

pub(super) fn build_target(
    single: bool,
    target: Target<'static, bool>,
) -> crate::Result<Program> {
    let registry = target.registry();
    let program = target.compile(single, vec![])?;
    const N: usize = REGISTRY.len();
    if program.source.entry != literal_id!(REGISTRY; entry) as u32
        || registry.len() != N || registry.symbols::<N>() != REGISTRY.symbols::<N>() {
        return Err(crate::Error::Statement("registry does not match the XMSS witness layout"));
    }
    Ok(program)
}
