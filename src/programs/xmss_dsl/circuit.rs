use super::layout::*;
use crate::dsl::{
    Definition, External, Program,
    typed::{Bit, ComponentBuilder, Scope as Builder, Selector, Word, lower_with},
};

// Full sponge states travel directly between rate blocks. Only the token and
// rate travel through the WOTS control and formatting components.
const STATE: u64 = u64::from_le_bytes(*b"XMSSstat");

fn id<'scope>(n: usize) -> Word<'scope> {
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
    invoke(b, id(SHORT), &[pp, &[h], &lanes].concat())
}
fn batch_target<'scope>(b: &mut Builder<'scope>, count: Word<'scope>) -> Word<'scope> {
    let [done] = advise(b, "batch end", &[count]);
    assert_unsigned(b, done, 1);
    select(b, done.bit(0), id(BATCH_DONE), id(BATCH))
}
fn entry() -> Definition {
    lower_with(1, |b| {
        let [n] = inputs(b);
        assert_unsigned(b, n, 32);
        let target = batch_target(b, n);
        invoke::<0>(b, target, &[Word::constant(0), n]);
        b.receive(&[])
    }).expect("valid XMSS entry definition")
}
fn batch(done: bool) -> Definition {
    lower_with(2, |b| {
        let [addr, count] = inputs(b);
        if done {
            eq(b, count, Word::constant(0));
        } else {
            let [left] = advise(b, "remaining", &[count]);
            assert_add(b, left, Word::constant(1), count, 32);
            let next = add32(b, addr, Word::constant(1));
            let target = batch_target(b, left);
            invoke::<0>(b, id(VERIFY), &[addr]);
            invoke::<0>(b, target, &[next, left]);
        }
        b.receive(&[])
    }).expect("valid XMSS batch definition")
}
fn verify(single: bool) -> Definition {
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
                id(WOTS),
                &[&[addr][..], pp, &[index], &pubrow[4..]].concat(),
            );
            b.assert_call(&id(PATH), &[pp, &[index], &leaf].concat(), &pubrow[..2]);
            return b.receive(&[]);
        }
        let top_epoch = slice(b, index, 16, 16);
        let top = xor(b, top_epoch, Word::constant(1 << 32));
        let pp = &pubrow[2..4];
        let mut message: [Word; 4] = pubrow[4..].try_into().unwrap();
        for (level, context) in [index, top].into_iter().enumerate() {
            let leaf = invoke::<2>(
                b,
                id(WOTS),
                &[&[addr][..], pp, &[context], &message].concat(),
            );
            let args = [pp, &[context], &leaf].concat();
            if level == 0 {
                let root = invoke::<2>(b, id(PATH), &args);
                message = [root[0], root[1], Word::constant(0), Word::constant(0)];
            } else {
                b.assert_call(&id(PATH), &args, &pubrow[..2]);
            }
        }
        b.receive(&[])
    }).expect("valid XMSS verify definition")
}
fn chain(position: usize, single: bool) -> Definition {
    lower_with(5, |b| {
        let [pp0, pp1, ctx, x, y] = inputs(b);
        assert_unsigned(b, ctx, 41);
        let pos = slice(b, ctx, 39, 2);
        eq(b, pos, id(position));
        if position == 3 {
            return b.receive(&[x, y]);
        }
        let h = header(b, ctx, 1, single);
        let value = short(b, &[pp0, pp1], h, [x, y, Word::constant(0), Word::constant(0), Word::constant(1), Word::constant(0)]);
        let low = slice(b, ctx, 0, 39);
        let next = xor(b, low, Word::constant(((position + 1) as u64) << 39));
        let end = invoke::<2>(
            b,
            id(CHAIN + position + 1),
            &[pp0, pp1, next, value[0], value[1]],
        );
        b.receive(&end)
    }).expect("valid XMSS chain definition")
}
fn wots(single: bool) -> Definition {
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
            id(WOTS_BLOCK),
            &[token, pp0, pp1, ctx, digest[0], digest[1], Word::constant(0), Word::constant(0)],
        );
        b.receive(&leaf)
    }).expect("valid XMSS wots definition")
}
fn wots_block(single: bool) -> Definition {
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
            let target = xor(b, pos, id(CHAIN));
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
        let first = lookup(b, sel, &FORMATTERS.map(|f| u64::from(f == FIRST)))
            .bit(0);
        let plain = lookup(b, sel, &FORMATTERS.map(|f| u64::from(f == PLAIN)))
            .bit(0);
        let first = mask_word(b, first, ends[13]);
        let plain = mask_word(b, plain, ends[17]);
        let next_pending = xor(b, first, plain);
        let upper = and(b, token, Word::constant(!15));
        let next_block = lookup(b, sel, &[1, 2, 3, 4, 5, 6, 7, 8]);
        let next_token = xor(b, upper, next_block);
        let formatter = lookup(b, sel, &FORMATTERS.map(|v| v as u64));
        let return_to = lookup(
            b,
            sel,
            &std::array::from_fn::<_, 8, _>(|i| sponge_return(i) as u64),
        );
        invoke::<0>(
            b,
            formatter,
            &[
                &[token, next_token, return_to, pp0, pp1, ctx, pending][..],
                &ends,
            ]
            .concat(),
        );
        let target = lookup(
            b,
            sel,
            &std::array::from_fn::<_, 8, _>(|i| block_successor(i) as u64),
        );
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
fn wots_done(single: bool) -> Definition {
    lower_with(8, |b| {
        let [token, _, _, _, lo, hi, sum, _] = inputs(b);
        let block = slice(b, token, 0, 4);
        eq(b, block, id(8));
        eq(b, lo, Word::constant(0));
        eq(b, hi, Word::constant(0));
        eq(b, sum, id(if single { 133 } else { 106 }));
        let state: [Word; 25] = advise(b, "sponge state", &[token]);
        receive_port(b, STATE, &[&[id(WOTS_DONE), token][..], &state].concat());
        b.receive(&state[..2])
    }).expect("valid XMSS wots_done definition")
}
fn path(done: bool, single: bool) -> Definition {
    lower_with(5, |b| {
        let [pp0, pp1, ctx, x, y] = inputs(b);
        let height_bit = if single { 5 } else { 4 };
        assert_unsigned(b, ctx, 33 + height_bit + u8::from(done));
        let level = slice(b, ctx, 33, height_bit + 1);
        if done {
            eq(b, level, id(1 << height_bit));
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
        let target = select(b, level.bit(height_bit), id(PATH_DONE), id(PATH));
        let root = invoke::<2>(b, target, &[pp0, pp1, next, v[0], v[1]]);
        b.receive(&root)
    }).expect("valid XMSS path definition")
}
fn formatter(kind: usize, single: bool) -> Definition {
    lower_with(25, |b| {
        let w: [Word; 25] = inputs(b);
        let mut rate = [Word::constant(0); 17];
        match kind {
            FIRST => {
                let epoch = slice(b, w[5], 0, 32);
                let layer = field(b, w[5], 32, 1, 55);
                let address = xor(b, epoch, layer);
                rate[..3].copy_from_slice(&[w[3], w[4], xor(b, address, Word::constant(2 << 56))]);
                rate[4..].copy_from_slice(&w[7..20]);
                send(b, STATE, &[&[id(FULL), w[0]][..], &[Word::constant(0); 25]].concat());
            }
            CARRY => {
                rate[0] = w[6];
                rate[1..].copy_from_slice(&w[7..23]);
            }
            PLAIN => rate.copy_from_slice(&w[7..24]),
            FINISH => {
                rate[0] = w[6];
                if single {
                    rate[1..13].copy_from_slice(&w[7..19]);
                    rate[13] = Word::constant(1);
                } else {
                    rate[1] = Word::constant(1);
                }
                rate[16] = Word::constant(1 << 63);
            }
            _ => unreachable!(),
        }
        invoke::<0>(b, id(FULL), &[&[w[2], w[0], w[1]][..], &rate].concat());
        b.receive(&[])
    }).expect("valid XMSS formatter definition")
}
fn sponge_short(single: bool) -> Definition {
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
        let out = invoke::<25>(b, id(PERMUTATION), &lanes);
        b.receive(&out[..2])
    }).expect("valid XMSS sponge_short definition")
}
fn sponge_full() -> Definition {
    lower_with(20, |b| {
        let w: [Word; 20] = inputs(b);
        let state: [Word; 25] = advise(b, "sponge state", &[w[1]]);
        receive_port(b, STATE, &[&[id(FULL), w[1]][..], &state].concat());
        let mut input = state;
        for (v, &rate) in input.iter_mut().zip(&w[3..]) {
            *v = xor(b, *v, rate);
        }
        let out = invoke::<25>(b, id(PERMUTATION), &input);
        send(b, STATE, &[&[w[0], w[2]][..], &out].concat());
        b.receive(&[])
    }).expect("valid XMSS sponge_full definition")
}
pub(super) fn build(single: bool) -> crate::Result<Program> {
    let mut definitions = vec![entry(), batch(false), batch(true), verify(single)];
    definitions.extend((0..4).map(|pos| chain(pos, single)));
    definitions.extend([wots(single), wots_block(single), wots_done(single), path(false, single), path(true, single)]);
    definitions.extend((FIRST..=FINISH).map(|kind| formatter(kind, single)));
    definitions.extend([sponge_short(single), sponge_full()]);
    let keccak = External {
        component: crate::programs::keccak::callable_permutation(PERMUTATION),
        inputs: 25,
        outputs: 25,
    };
    Program::compile_with_externals(ROOT as u32, definitions, vec![keccak])
}
