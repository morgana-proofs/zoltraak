use super::layout::*;
use crate::dsl::{Bit, Builder, Definition, External, Program, Word};

// Full sponge states travel directly between rate blocks. Only the token and
// rate travel through the WOTS control and formatting components.
const STATE: u64 = u64::from_le_bytes(*b"XMSSstat");
const Z: Word = Word::constant(0);
const ONE: Word = Word::constant(1);

fn id(n: usize) -> Word {
    Word::constant(n as u64)
}
fn inputs<const N: usize>(b: &Builder) -> [Word; N] {
    std::array::from_fn(|i| b.input(i))
}
fn advise<const N: usize>(b: &mut Builder, site: &'static str, args: &[Word]) -> [Word; N] {
    b.advice(site, args, N).try_into().unwrap()
}
fn invoke<const N: usize>(b: &mut Builder, target: Word, args: &[Word]) -> [Word; N] {
    b.call(target, args, N).try_into().unwrap()
}
fn eq(b: &mut Builder, a: Word, c: Word) {
    let d = b.xor(a, c);
    b.assert_unsigned(d, 0);
}
fn gated_eq(b: &mut Builder, flag: Bit, a: Word, c: Word) {
    let d = b.xor(a, c);
    for i in 0..64 {
        b.assert_bit_product(flag, d.bit(i), Z.bit(0));
    }
}
fn select(b: &mut Builder, flag: Bit, yes: Word, no: Word) -> Word {
    let d = b.xor(yes, no);
    let v = b.mask(flag, d);
    b.xor(no, v)
}
fn field(b: &mut Builder, w: Word, from: u8, n: u8, to: u8) -> Word {
    let v = b.slice(w, from, n);
    b.rotate_left(v, to.into())
}
fn header(b: &mut Builder, ctx: Word, kind: u64, single: bool) -> Word {
    let epoch = b.slice(ctx, 0, 32);
    let layer = field(b, ctx, 32, 1, 37);
    let base = b.xor(epoch, Word::constant(kind << 38));
    let base = b.xor(base, layer);
    match kind {
        1 => {
            let ordinal = field(b, ctx, 33, 6, 45);
            let position = field(b, ctx, 39, 2, 43);
            let v = b.xor(base, ordinal);
            b.xor(v, position)
        }
        3 => {
            let level = field(b, ctx, 33, if single { 6 } else { 5 }, 32);
            b.xor(base, level)
        }
        12 => {
            let level = field(b, ctx, 32, 1, 51);
            let pad = b.xor(level, Word::constant(1 << 51));
            b.xor(base, pad)
        }
        _ => unreachable!(),
    }
}
fn short(b: &mut Builder, pp: &[Word], h: Word, lanes: [Word; 6]) -> [Word; 2] {
    invoke(b, id(SHORT), &[pp, &[h], &lanes].concat())
}
fn batch_target(b: &mut Builder, count: Word) -> Word {
    let [done] = advise(b, "batch end", &[count]);
    b.assert_unsigned(done, 1);
    select(b, done.bit(0), id(BATCH_DONE), id(BATCH))
}
fn entry() -> Definition {
    let mut b = Builder::new(1);
    let [n] = inputs(&b);
    b.assert_unsigned(n, 32);
    let target = batch_target(&mut b, n);
    invoke::<0>(&mut b, target, &[Z, n]);
    b.finish(&[])
}
fn batch(done: bool) -> Definition {
    let mut b = Builder::new(2);
    let [addr, count] = inputs(&b);
    if done {
        eq(&mut b, count, Z);
    } else {
        let [left] = advise(&mut b, "remaining", &[count]);
        b.assert_add32(left, ONE, count);
        let next = b.add32(addr, ONE);
        let target = batch_target(&mut b, left);
        invoke::<0>(&mut b, id(VERIFY), &[addr]);
        invoke::<0>(&mut b, target, &[next, left]);
    }
    b.finish(&[])
}
fn verify(single: bool) -> Definition {
    let mut b = Builder::new(1);
    let [addr] = inputs(&b);
    let pubrow: [Word; 8] = advise(&mut b, "public row", &[addr]);
    b.receive(2, &[&[addr][..], &pubrow].concat());
    let [index] = advise(&mut b, "leaf index", &[]);
    b.assert_unsigned(index, 32);
    if single {
        let pp = &pubrow[2..4];
        let leaf = invoke::<2>(
            &mut b,
            id(WOTS),
            &[&[addr][..], pp, &[index], &pubrow[4..]].concat(),
        );
        b.assert_call(id(PATH), &[pp, &[index], &leaf].concat(), &pubrow[..2]);
        return b.finish(&[]);
    }
    let top_epoch = b.slice(index, 16, 16);
    let top = b.xor(top_epoch, Word::constant(1 << 32));
    let pp = &pubrow[2..4];
    let mut message: [Word; 4] = pubrow[4..].try_into().unwrap();
    for (level, context) in [index, top].into_iter().enumerate() {
        let leaf = invoke::<2>(
            &mut b,
            id(WOTS),
            &[&[addr][..], pp, &[context], &message].concat(),
        );
        let args = [pp, &[context], &leaf].concat();
        if level == 0 {
            let root = invoke::<2>(&mut b, id(PATH), &args);
            message = [root[0], root[1], Z, Z];
        } else {
            b.assert_call(id(PATH), &args, &pubrow[..2]);
        }
    }
    b.finish(&[])
}
fn chain(position: usize, single: bool) -> Definition {
    let mut b = Builder::new(5);
    let [pp0, pp1, ctx, x, y] = inputs(&b);
    b.assert_unsigned(ctx, 41);
    let pos = b.slice(ctx, 39, 2);
    eq(&mut b, pos, id(position));
    if position == 3 {
        return b.finish(&[x, y]);
    }
    let h = header(&mut b, ctx, 1, single);
    let value = short(&mut b, &[pp0, pp1], h, [x, y, Z, Z, ONE, Z]);
    let low = b.slice(ctx, 0, 39);
    let next = b.xor(low, Word::constant(((position + 1) as u64) << 39));
    let end = invoke::<2>(
        &mut b,
        id(CHAIN + position + 1),
        &[pp0, pp1, next, value[0], value[1]],
    );
    b.finish(&end)
}
fn wots(single: bool) -> Definition {
    let mut b = Builder::new(8);
    let [addr, pp0, pp1, ctx, m0, m1, m2, m3] = inputs(&b);
    b.assert_unsigned(addr, 32);
    b.assert_unsigned(ctx, if single { 32 } else { 33 });
    let [r0, r1] = advise(&mut b, "randomizer", &[ctx]);
    let layer = ctx.bit(32);
    let lanes = if single {
        [m0, m1, m2, m3, r0, r1]
    } else {
        [
            m0,
            m1,
            select(&mut b, layer, r0, m2),
            select(&mut b, layer, r1, m3),
            select(&mut b, layer, ONE, r0),
            select(&mut b, layer, Z, r1),
        ]
    };
    let h = header(&mut b, ctx, 12, single);
    let digest = short(&mut b, &[pp0, pp1], h, lanes);
    if !single {
        b.assert_unsigned(digest[1], 52);
    }
    let addr = b.rotate_left(addr, 5);
    let layer = field(&mut b, ctx, 32, 1, 4);
    let token = b.xor(addr, layer);
    let leaf = invoke::<2>(
        &mut b,
        id(WOTS_BLOCK),
        &[token, pp0, pp1, ctx, digest[0], digest[1], Z, Z],
    );
    b.finish(&leaf)
}
fn wots_block(single: bool) -> Definition {
    let mut b = Builder::new(8);
    let [token, pp0, pp1, ctx, lo, hi, in_sum, pending] = inputs(&b);
    b.assert_bit_eq(token.bit(3), Z.bit(0));
    let block = b.slice(token, 0, 3);
    let sel = b.decode(block, 3);
    let counts = if single { SINGLE_COUNTS } else { CHAIN_COUNTS };
    let mask = b.lookup(sel, &counts.map(|n| (1u64 << (2 * n)) - 1));
    let digits = b.and(lo, mask);
    let disabled = b.xor(mask, Word::constant((1 << 18) - 1));
    let positions = b.xor(digits, disabled);
    let starts: [Word; 18] = advise(&mut b, "chain values", &[ctx, block]);
    let [prefixes, sum] = advise(&mut b, "checksum bytes", &[digits, in_sum]);
    let mut prev = in_sum;
    let mut ends = Vec::with_capacity(18);
    for (i, start) in starts.as_chunks::<2>().0.iter().enumerate() {
        let digit = b.slice(digits, (2 * i) as u8, 2);
        let next = if i < 8 {
            b.slice(prefixes, (8 * i) as u8, 8)
        } else {
            sum
        };
        b.assert_add(prev, digit, next, 8);
        prev = next;
        let pos = b.slice(positions, (2 * i) as u8, 2);
        let ordinal = b.lookup(sel, &CHAIN_STARTS.map(|n| (((n + i) & 63) as u64) << 33));
        let position = b.rotate_left(pos, 39);
        let c = b.xor(ctx, ordinal);
        let c = b.xor(c, position);
        let target = b.xor(pos, id(CHAIN));
        ends.extend(invoke::<2>(
            &mut b,
            target,
            &[pp0, pp1, c, start[0], start[1]],
        ));
    }
    let shift = b.lookup(sel, &counts.map(|n| 2 * n as u64));
    let [next_lo, next_hi] = advise(&mut b, "shift digest", &[lo, hi, shift]);
    for n in [if single { 12u8 } else { 0 }, 14, 16, 18] {
        let active = b
            .lookup(sel, &counts.map(|k| u64::from(2 * k == n as usize)))
            .bit(0);
        let low = b.slice(lo, n, 64 - n);
        let high = if n == 0 {
            Z
        } else {
            field(&mut b, hi, 0, n, 64 - n)
        };
        let expected = b.xor(low, high);
        let upper = b.slice(hi, n, 64 - n);
        gated_eq(&mut b, active, next_lo, expected);
        gated_eq(&mut b, active, next_hi, upper);
    }
    let first = b
        .lookup(sel, &FORMATTERS.map(|f| u64::from(f == FIRST)))
        .bit(0);
    let plain = b
        .lookup(sel, &FORMATTERS.map(|f| u64::from(f == PLAIN)))
        .bit(0);
    let first = b.mask(first, ends[13]);
    let plain = b.mask(plain, ends[17]);
    let next_pending = b.xor(first, plain);
    let upper = b.and(token, Word::constant(!15));
    let next_block = b.lookup(sel, &[1, 2, 3, 4, 5, 6, 7, 8]);
    let next_token = b.xor(upper, next_block);
    let formatter = b.lookup(sel, &FORMATTERS.map(|v| v as u64));
    let return_to = b.lookup(
        sel,
        &std::array::from_fn::<_, 8, _>(|i| sponge_return(i) as u64),
    );
    invoke::<0>(
        &mut b,
        formatter,
        &[
            &[token, next_token, return_to, pp0, pp1, ctx, pending][..],
            &ends,
        ]
        .concat(),
    );
    let target = b.lookup(
        sel,
        &std::array::from_fn::<_, 8, _>(|i| block_successor(i) as u64),
    );
    let leaf = invoke::<2>(
        &mut b,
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
    b.finish(&leaf)
}
fn wots_done(single: bool) -> Definition {
    let mut b = Builder::new(8);
    let [token, _, _, _, lo, hi, sum, _] = inputs(&b);
    let block = b.slice(token, 0, 4);
    eq(&mut b, block, id(8));
    eq(&mut b, lo, Z);
    eq(&mut b, hi, Z);
    eq(&mut b, sum, id(if single { 133 } else { 106 }));
    let state: [Word; 25] = advise(&mut b, "sponge state", &[token]);
    b.receive(STATE, &[&[id(WOTS_DONE), token][..], &state].concat());
    b.finish(&state[..2])
}
fn path(done: bool, single: bool) -> Definition {
    let mut b = Builder::new(5);
    let [pp0, pp1, ctx, x, y] = inputs(&b);
    let height_bit = if single { 5 } else { 4 };
    b.assert_unsigned(ctx, 33 + height_bit + u8::from(done));
    let level = b.slice(ctx, 33, height_bit + 1);
    if done {
        eq(&mut b, level, id(1 << height_bit));
        return b.finish(&[x, y]);
    }
    let sib: [Word; 2] = advise(&mut b, "sibling", &[ctx]);
    let mut left = [x, y];
    let mut right = sib;
    for i in 0..2 {
        let diff = b.xor(left[i], right[i]);
        let mask = b.mask(ctx.bit(0), diff);
        left[i] = b.xor(left[i], mask);
        right[i] = b.xor(right[i], mask);
    }
    let level = b.add32(level, ONE);
    b.assert_unsigned(level, height_bit + 1);
    let epoch = b.slice(ctx, 1, 31);
    let layer = field(&mut b, ctx, 32, 1, 32);
    let next = b.xor(epoch, layer);
    let level_bits = b.rotate_left(level, 33);
    let next = b.xor(next, level_bits);
    let h = header(&mut b, next, 3, single);
    let v = short(
        &mut b,
        &[pp0, pp1],
        h,
        [left[0], left[1], right[0], right[1], ONE, Z],
    );
    let target = select(&mut b, level.bit(height_bit), id(PATH_DONE), id(PATH));
    let root = invoke::<2>(&mut b, target, &[pp0, pp1, next, v[0], v[1]]);
    b.finish(&root)
}
fn formatter(kind: usize, single: bool) -> Definition {
    let mut b = Builder::new(25);
    let w: [Word; 25] = inputs(&b);
    let mut rate = [Z; 17];
    match kind {
        FIRST => {
            let epoch = b.slice(w[5], 0, 32);
            let layer = field(&mut b, w[5], 32, 1, 55);
            let address = b.xor(epoch, layer);
            rate[..3].copy_from_slice(&[w[3], w[4], b.xor(address, Word::constant(2 << 56))]);
            rate[4..].copy_from_slice(&w[7..20]);
            b.send(STATE, &[&[id(FULL), w[0]][..], &[Z; 25]].concat());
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
                rate[13] = ONE;
            } else {
                rate[1] = ONE;
            }
            rate[16] = Word::constant(1 << 63);
        }
        _ => unreachable!(),
    }
    invoke::<0>(&mut b, id(FULL), &[&[w[2], w[0], w[1]][..], &rate].concat());
    b.finish(&[])
}
fn sponge_short(single: bool) -> Definition {
    let mut b = Builder::new(9);
    let w: [Word; 9] = inputs(&b);
    let mut lanes = [Z; 25];
    lanes[..2].copy_from_slice(&w[..2]);
    let lo = b.slice(w[2], 0, if single { 38 } else { 37 });
    let hi = if single {
        field(&mut b, w[2], 38, 7, 56)
    } else {
        field(&mut b, w[2], 37, 8, 55)
    };
    lanes[2] = b.xor(lo, hi);
    lanes[4..10].copy_from_slice(&w[3..]);
    let ordinal = b.slice(w[2], 45, 6);
    lanes[6] = b.xor(lanes[6], ordinal);
    lanes[10] = b.slice(w[2], 51, 1);
    lanes[16] = Word::constant(1 << 63);
    let out = invoke::<25>(&mut b, id(PERMUTATION), &lanes);
    b.finish(&out[..2])
}
fn sponge_full() -> Definition {
    let mut b = Builder::new(20);
    let w: [Word; 20] = inputs(&b);
    let state: [Word; 25] = advise(&mut b, "sponge state", &[w[1]]);
    b.receive(STATE, &[&[id(FULL), w[1]][..], &state].concat());
    let mut input = state;
    for (v, &rate) in input.iter_mut().zip(&w[3..]) {
        *v = b.xor(*v, rate);
    }
    let out = invoke::<25>(&mut b, id(PERMUTATION), &input);
    b.send(STATE, &[&[w[0], w[2]][..], &out].concat());
    b.finish(&[])
}
pub(super) fn build(single: bool) -> crate::Result<Program> {
    let mut definitions = vec![entry(), batch(false), batch(true), verify(single)];
    definitions.extend((0..4).map(|pos| chain(pos, single)));
    definitions.extend([
        wots(single),
        wots_block(single),
        wots_done(single),
        path(false, single),
        path(true, single),
    ]);
    definitions.extend((FIRST..=FINISH).map(|kind| formatter(kind, single)));
    definitions.extend([sponge_short(single), sponge_full()]);
    let keccak = External {
        component: crate::programs::keccak::callable_permutation(PERMUTATION),
        inputs: 25,
        outputs: 25,
    };
    Program::compile_with_externals(ROOT as u32, definitions, vec![keccak])
}
