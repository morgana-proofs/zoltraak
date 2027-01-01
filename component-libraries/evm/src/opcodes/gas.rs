//! Pure Osaka instruction costs. The runner authenticates access history
//! and transaction-start values. These calculations perform no state access.
use crate::{
    Wire,
    bytes::is_zero,
    channels::{equal, join_words, require, width, zero},
    memory::memory_cost,
};
use rcs::dsl::build::{
    Builder, Config, Dag, U, Val, advice, component,
    helpers::{broadcast, checked_add, checked_sub, overflowing_add, overflowing_sub, select},
    primitives::{not, shift_up, sign_ext_high, split, xor, zero_ext_high},
    scoped,
};

fn same(b: &mut Builder<impl Config>, x: Wire, y: Wire) -> Wire {
    let diff = b.apply(xor, (width(x, 256), width(y, 256)));
    is_zero(b, diff)
}

fn amount(b: &mut Builder<impl Config>, n: i16) -> Wire {
    b.constant(16, &[n as u16 as u64])
}

pub fn sload(b: &mut Builder<impl Config>, warm: Wire) -> Wire {
    let hit = b.constant(32, &[100]);
    let miss = b.constant(32, &[2100]);
    select(b, warm, hit, miss)
}

/// EIP-2200 sentry. Check before touching storage even for a no-op write.
pub fn below_sstore_sentry(b: &mut Builder<impl Config>, remaining: Wire) -> Wire {
    let minimum = b.constant(32, &[2301]);
    overflowing_sub(b, width(remaining, 32), minimum).1
}

/// Return the immediate u32 charge and separate two's-complement i32 refund
/// adjustment. The refund can be negative in a child frame. Apply it only
/// on a successful write and let the transaction journal own rollback.
#[scoped]
pub fn sstore(
    b: &mut Builder,
    original: Wire,
    current: Wire,
    new: Wire,
    warm: Wire,
) -> (Wire, Wire) {
    let unchanged = same(b, current, new);
    let clean = same(b, original, current);
    let restored = same(b, original, new);
    let original_zero = is_zero(b, original);
    let current_zero = is_zero(b, current);
    let new_zero = is_zero(b, new);

    let zero = amount(b, 0);
    let access = amount(b, 100);
    let set = amount(b, 20000);
    let reset = amount(b, 2900);
    let cold = amount(b, 2100);
    let surcharge = select(b, warm, zero, cold);
    let first_change = select(b, original_zero, set, reset);
    let changed = b.apply(not, unchanged);
    let fresh = b.and(clean, changed);
    let base = select(b, fresh, first_change, access);
    let debit = checked_add(b, base, surcharge);

    // Restoring a nonzero value after a clear combines -4800 and +2800.
    // Encode the mutually exclusive totals directly, without signed carries.
    let clear = amount(b, 4800);
    let undo_clear = amount(b, -4800);
    let undo_reset = amount(b, 2800);
    let restore_cleared = amount(b, -2000);
    let restore_empty = amount(b, 19900);
    let from_zero = select(b, restored, restore_cleared, undo_clear);
    let from_value = select(b, restored, undo_reset, zero);
    let from_value = select(b, new_zero, clear, from_value);
    let existing = select(b, current_zero, from_zero, from_value);
    let empty = select(b, restored, restore_empty, zero);
    let delta = select(b, original_zero, empty, existing);
    let delta = select(b, unchanged, zero, delta);
    (
        b.apply(zero_ext_high, (debit, 32)),
        b.apply(sign_ext_high, (delta, 32)),
    )
}

// A 32-bit gas balance at a positive rate buys fewer than 2^32 words.
// On success the byte length is therefore strictly below 2^37.
pub(crate) const PAID_LENGTH_BITS: usize = 32 + 5;

/// Candidate balance and success bit for rate * ceil(len / 32).
/// Only use the balance on success.
pub fn words(b: &mut Builder<impl Config>, gas: Wire, len: Wire, rate: u32) -> (Wire, Wire) {
    let len = width(len, 256);
    if rate == 0 {
        return (gas, b.constant(1, &[1]));
    }
    let (remaining, errors) = word_charge(b, gas, len, rate);
    (remaining, is_zero(b, errors))
}

// Keep the error bits separate so the charging path can require each
// to be zero directly. A straight-line quote still returns a validity bit.
pub(crate) fn word_charge(
    b: &mut Builder<impl Config>,
    gas: Wire,
    len: Wire,
    rate: u32,
) -> (Wire, Wire) {
    assert_ne!(rate, 0);
    let len = width(len, 256);
    // A positive rate cannot buy 2^32 words. Keep both the high bits
    // and the carry from rounding, including for a maximal stack value.
    let (bytes, high) = b.apply(split, (len, PAID_LENGTH_BITS));
    let bias = b.constant(PAID_LENGTH_BITS, &[31]);
    let (rounded, carry) = overflowing_add(b, bytes, bias);
    let (_, words) = b.apply(split, (rounded, 5));
    // Both factors fit in 32 bits. Rates 3 and 6 need one addition.
    let words = b.apply(zero_ext_high, (words, 64));
    let mut fee = words;
    for bit in (0..rate.ilog2()).rev() {
        fee = b.apply(shift_up, (fee, 1));
        if rate & (1 << bit) != 0 {
            fee = checked_add(b, fee, words);
        }
    }
    let gas = b.apply(zero_ext_high, (width(gas, 32), 64));
    let (remaining, short) = overflowing_sub(b, gas, fee);
    let errors = join_words(b, &[high, carry, short]);
    (b.apply(split, (remaining, 32)).0, errors)
}

// The low 26 bits suffice for expansion. Keep the discarded offset
// separate because a zero byte count ignores even a 256-bit address.
#[derive(Clone, Copy)]
pub(crate) struct MemoryRequest {
    pub offset: Wire,
    pub needed: Wire,
    pub nonempty: Wire,
    high: Wire,
    errors: Wire,
}

#[doc(hidden)]
#[advice(pure)]
pub fn fits_range<const N: usize>(prior: U<1>, nonempty: U<1>, high: U<230>, errors: U<N>) -> U<1> {
    let fits = prior.bit(0)
        && (!nonempty.bit(0) || high.words().iter().all(|&w| w == 0))
        && errors.words().as_ref().iter().all(|&w| w == 0);
    U::<1>::from_words([u64::from(fits)])
}

impl MemoryRequest {
    // Straight-line quotes and the rejected path need a validity bit.
    fn valid(&self, b: &mut Builder<impl Config>) -> Wire {
        let fits = is_zero(b, self.high);
        let outside = b.apply(not, fits);
        let invalid = b.and(outside, self.nonempty);
        let errors = join_words(b, &[self.errors, invalid]);
        is_zero(b, errors)
    }

    // One decision for a range, or for both CALL ranges plus the fee.
    // Success checks the high bits directly, without a carry chain.
    pub(crate) fn accept(
        b: &mut Builder<impl Config>,
        requests: &[Self],
        paid: Option<Wire>,
    ) -> bool {
        let mut hint = Val::from(paid.unwrap_or_else(|| b.constant(1, &[1])));
        for r in requests {
            [hint] =
                fits_range::apply(b, [hint, r.nonempty.into(), r.high.into(), r.errors.into()]);
        }
        if b.decide(hint) {
            if let Some(paid) = paid {
                require(b, paid);
            }
            for r in requests {
                let mask = b.apply(broadcast, (r.nonempty, 0, r.high.bits()));
                let clear = zero(b, r.high.bits());
                b.assert_and(mask, r.high, clear);
                let clear = zero(b, r.errors.bits());
                equal(b, r.errors, clear);
            }
            true
        } else {
            let mut valid = requests[0].valid(b);
            for r in &requests[1..] {
                let fits = r.valid(b);
                valid = b.and(valid, fits);
            }
            if let Some(paid) = paid {
                valid = b.and(valid, paid);
            }
            let no = zero(b, 1);
            equal(b, valid, no);
            false
        }
    }
}

pub(crate) fn memory_request(
    b: &mut Builder<impl Config>,
    offset: Wire,
    length: Wire,
) -> MemoryRequest {
    let (base, high) = b.apply(split, (width(offset, 256), 26));
    assert!(matches!(length.bits(), PAID_LENGTH_BITS | 256));
    let (len, excess) = b.apply(split, (length, 26));
    // Excess length bits always fail. A zero length ignores the entire offset.
    let empty = is_zero(b, len);
    let nonempty = b.apply(not, empty);
    let clear = zero(b, 26);
    let base = select(b, empty, clear, base);
    let (end, carry) = overflowing_add(b, base, len);
    let bias = b.constant(26, &[31]);
    let (rounded, overflow) = overflowing_add(b, end, bias);
    let (_, needed) = b.apply(split, (rounded, 5));
    let errors = join_words(b, &[excess, carry, overflow]);
    let offset = b.apply(zero_ext_high, (base, 256));
    MemoryRequest {
        offset,
        needed,
        nonempty,
        high,
        errors,
    }
}

/// Branch-free quote for straight-line components. Only use the normalized
/// offset, new extent and gas balance when the success bit is set.
pub fn expansion(
    b: &mut Builder<impl Config>,
    gas: Wire,
    old: Wire,
    offset: Wire,
    length: Wire,
) -> (Wire, Wire, Wire, Wire) {
    let request = memory_request(b, offset, length);
    let valid = request.valid(b);
    let MemoryRequest { offset, needed, .. } = request;
    let old = width(old, 21);
    let (_, grow) = overflowing_sub(b, old, needed);
    let words = select(b, grow, needed, old);
    let before = memory_cost(b, old);
    let after = memory_cost(b, words);
    let fee = checked_sub(b, after, before);
    let (remaining, short) = expansion_balance(b, gas, fee);
    let paid = b.apply(not, short);
    let ok = b.and(valid, paid);
    (offset, words, remaining, ok)
}

// CALL has two ranges. Quote their joint expansion once in a synchronous
// component so its three paths do not replicate the caller's dispatch tree.
#[component(wtns_inputs = [21, 21, 21])]
pub fn call_expansion(b: &mut Builder) {
    let [old, input, output] = std::array::from_fn(|i| b.wtns_input(i));
    let (_, larger) = overflowing_sub(b, input, output);
    let needed = select(b, larger, output, input);
    let quote = match crate::memory::growth_fee(b, old, needed) {
        Some(fee) => [needed, fee],
        None => [old, zero(b, 34)],
    };
    b.wtns_return(quote);
}

// Only use the low 32 bits if the full 34-bit subtraction did not borrow.
pub(crate) fn expansion_balance(
    b: &mut Builder<impl Config>,
    gas: Wire,
    fee: Wire,
) -> (Wire, Wire) {
    let gas = b.apply(zero_ext_high, (width(gas, 32), 34));
    let (remaining, short) = overflowing_sub(b, gas, fee);
    (b.apply(split, (remaining, 32)).0, short)
}

/// EIP-2929 charges the destination and, independently, a delegation target.
pub fn access(b: &mut Builder<impl Config>, warm: Wire) -> Wire {
    let hit = b.constant(32, &[100]);
    let miss = b.constant(32, &[2600]);
    select(b, warm, hit, miss)
}

/// CALL and CALLCODE pay for value before the target account is read.
pub fn transfer_cost(b: &mut Builder<impl Config>, value: Wire) -> Wire {
    let fee = b.constant(32, &[9000]);
    let free = zero(b, 32);
    select(b, value, fee, free)
}

/// Only a funded CALL or SELFDESTRUCT can open a dead account.
pub fn new_account_cost(b: &mut Builder<impl Config>, value: Wire, dead: Wire) -> Wire {
    let fee = b.constant(32, &[25000]);
    let free = zero(b, 32);
    let create = b.and(value, dead);
    select(b, create, fee, free)
}

pub fn cap(b: &mut Builder<impl Config>, gas: Wire) -> Wire {
    let reserve = b.apply(rcs::dsl::build::primitives::shift_down, (width(gas, 32), 6));
    checked_sub(b, gas, reserve)
}

/// Compare at stack width before narrowing the capped debit. Stipend
/// belongs only to the child grant, including on an early failed attempt.
pub fn forward(
    b: &mut Builder<impl Config>,
    gas: Wire,
    requested: Wire,
    value: Wire,
) -> crate::Forwarded {
    let limit = cap(b, gas);
    let wide = b.apply(zero_ext_high, (limit, 256));
    let (_, small) = overflowing_sub(b, width(requested, 256), wide);
    let low = b.apply(split, (requested, 32)).0;
    let debit = select(b, small, low, limit);
    let stipend = b.constant(32, &[2300]);
    let none = zero(b, 32);
    let extra = select(b, value, stipend, none);
    let grant = checked_add(b, debit, extra);
    crate::Forwarded { debit, grant }
}

/// The root is depth zero. At depth 1023 the next birth would overflow.
pub fn can_enter(b: &mut Builder<impl Config>, depth: Wire, balance: Wire, value: Wire) -> Wire {
    let one = b.constant(10, &[1]);
    let (_, full) = overflowing_add(b, width(depth, 10), one);
    let (_, short) = overflowing_sub(b, width(balance, 256), width(value, 256));
    let room = b.apply(not, full);
    let enough = b.apply(not, short);
    b.and(room, enough)
}

/// SELFDESTRUCT has no warm surcharge. A cold beneficiary pays 2600
/// in addition to the base fee, before the account is read.
pub fn destruction(b: &mut Builder<impl Config>, warm: Wire) -> Wire {
    let base = b.constant(32, &[5000]);
    let cold = b.constant(32, &[7600]);
    select(b, warm, base, cold)
}
