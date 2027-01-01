//! Two transactions exercising the context library without any opcode logic.
use evm::{
    Boundary, Catalog, Context, Coordinator, DataKind, Evm, FrameInfo, Frames, Kv, MemoryRange,
    Outcome, Ram, Rom, Slot, Stack, Table,
};
use rcs::dsl::build::{custom::keccak, primitives::*, *};

type B<'a> = Builder<'a, Evm>;
type W = AffineUN;

fn word(b: &mut B, n: u64) -> W {
    b.constant(256, &[n, 0, 0, 0])
}
fn expect(b: &mut B, x: W, n: u64) {
    let mut words = vec![0; x.bits().div_ceil(64)];
    words[0] = n;
    let expected = b.constant(x.bits(), &words);
    b.assert_and(x, x, expected);
}

struct Fixture {
    root: FrameInfo,
    child: FrameInfo,
    storage: Slot,
    local: Slot,
    binding: Slot,
    first: W,
    second: W,
    index: W,
    gas: W,
    budget: W,
    third: W,
    extent: W,
}

fn fixture(b: &mut B) -> Fixture {
    let account = b.constant(160, &[12, 3, 1]);
    let caller = b.constant(160, &[13, 0, 0]);
    let key = word(b, 0);
    let root = FrameInfo {
        account,
        caller,
        value: word(b, 5),
        read_only: b.constant(1, &[0]),
    };
    Fixture {
        root,
        child: FrameInfo {
            caller: account,
            value: word(b, 7),
            ..root
        },
        storage: Table::Storage.at(account, key),
        local: Table::Transient.at(account, key),
        binding: Table::Account.at(account, key),
        first: b.constant(32, &[1]),
        second: b.constant(32, &[2]),
        index: b.constant(32, &[0]),
        gas: b.constant(32, &[200_000]),
        budget: b.constant(32, &[2_000]),
        third: b.constant(21, &[2]),
        extent: b.constant(21, &[3]),
    }
}

#[component(wtns_inputs = [256])]
pub fn echo(b: &mut Builder<Evm>) {
    b.wtns_return([b.wtns_input(0)]);
}

fn echo_word(b: &mut B, input: W) -> W {
    b.call_sync(id!(echo), &[input], [256])[0]
}

#[component(wtns_inputs = [32,21,1], unconstr_inputs = [64,64,64])]
pub fn root(b: &mut Builder<Evm>) {
    let f = fixture(b);
    let mut catalog = Catalog::default();
    for (i, value) in [0x42, 0x43, 0x99].into_iter().enumerate() {
        let key = b.to_wtns(b.unconstr_input(i));
        let (index, image) = b.apply(split, (key, 32));
        let payload = word(b, value);
        catalog.publish(b, image, index, payload);
    }
    let initial = word(b, 7);
    let initial_code = word(b, 1);
    catalog.open(b, f.storage, initial);
    catalog.open(b, f.binding, initial_code);
    let reset = Table::Account.at(f.root.account, word(b, 4));
    let none = word(b, 0);
    catalog.open(b, reset, none);

    let tx = b.constant(24, &[1]);
    let gas = b.wtns_input(0);
    let extent = b.wtns_input(1);
    let caller = FrameInfo {
        read_only: b.wtns_input(2),
        ..f.root
    };
    let mut ctx = Context::begin(b, tx, f.first, gas, caller);
    let fetched = ctx.fetch(f.index);
    expect(ctx.b, fetched, 0x42);
    // Use the call results in reverse order. Each pop must observe its preceding push.
    let other = word(ctx.b, 0x24);
    let early = echo_word(ctx.b, other);
    let result = echo_word(ctx.b, fetched);
    ctx.push(result);
    let recovered = ctx.pop();
    expect(ctx.b, recovered, 0x42);
    ctx.push(early);
    let second = ctx.pop();
    expect(ctx.b, second, 0x24);
    // Exercise the backend permutation alongside scheduled advice. Its
    // output must be delivered before the dependent stack mutation.
    let blank = ctx.b.constant(1600, &[0; 25]);
    let permuted = ctx.b.keccak_f(id!(keccak), blank);
    let (prefix, _) = ctx.b.apply(split, (permuted, 256));
    ctx.push(prefix);
    let returned = ctx.pop();
    let (first_lane, _) = ctx.b.apply(split, (returned, 64));
    expect(ctx.b, first_lane, 0xf1258f7940e1dde7);
    ctx.push(recovered);
    let index = ctx.b.constant(21, &[0]);
    ctx.grow_memory(extent);
    ctx.store(index, fetched);
    let eight = word(ctx.b, 8);
    let nine = word(ctx.b, 9);
    ctx.set(f.storage, eight);
    let original = ctx.original_storage(f.storage.account, f.storage.index);
    expect(ctx.b, original, 7);
    ctx.set(f.local, nine);
    let pc = ctx.b.constant(32, &[77]);
    let opcode = ctx.b.constant(8, &[63]);
    ctx.set_instruction(pc, opcode);

    // A successful grandchild installs a code handle. Reverting the child
    // must undo both levels, including the transient write.
    let input = range(&mut ctx, 0, 1);
    let output = range(&mut ctx, 2, 2);
    ctx.enter_call(f.second, f.budget, f.child, input, output);
    bounds(&mut ctx, DataKind::Calldata, 0, 1);
    let from_parent = ctx.load_parent_word(index);
    expect(ctx.b, from_parent, 0x42);
    let nested = ctx.frame_info();
    expect(ctx.b, nested.value, 7);
    ctx.grow_memory(f.extent);
    let dirty = ctx.b.constant(256, &[u64::MAX; 4]);
    ctx.store(f.third, dirty);
    ctx.push(dirty);
    ctx.set(f.storage, dirty);
    let inner_gas = ctx.b.constant(32, &[1_000]);
    ctx.enter_create(f.second, inner_gas, f.child);
    bounds(&mut ctx, DataKind::Calldata, 0, 0);
    let thirteen = word(ctx.b, 13);
    let code = word(ctx.b, 2);
    ctx.set(f.storage, thirteen);
    ctx.set(f.binding, code);
    ctx.set(f.local, thirteen);
    ctx.leave_create(Outcome::Success, None);
    let created = ctx.pop();
    let address = ctx.b.apply(zero_ext_high, (f.child.account, 256));
    ctx.b.assert_and(created, created, address);
    bounds(&mut ctx, DataKind::Returndata, 0, 0);
    let value = ctx.get(f.storage);
    expect(ctx.b, value, 13);
    let bytes = range(&mut ctx, 63, 5);
    ctx.leave_call(Outcome::Revert, Some(bytes));
    status(&mut ctx, 0);
    ctx.dispatch_opcode();
    b.wtns_return([]);
}

#[component(wtns_inputs = evm::HOT_WIDTHS)]
pub fn resume(b: &mut Builder<Evm>) {
    let f = fixture(b);
    let mut ctx = Context::receive(b);
    let pc = ctx.hot().pc();
    expect(ctx.b, pc, 78);
    // The height in the incoming hot tuple is the live stack cursor.
    let top = ctx.b.constant(10, &[0]);
    let low = ctx.peek(top);
    ctx.push(low);
    let replacement = word(ctx.b, 0xaa);
    ctx.replace(top, replacement);
    let popped = ctx.pop();
    expect(ctx.b, popped, 0xaa);
    let root_info = ctx.frame_info();
    expect(ctx.b, root_info.value, 5);
    for (key, expected) in [(f.storage, 8), (f.local, 9), (f.binding, 1)] {
        let x = ctx.get(key);
        expect(ctx.b, x, expected);
    }

    let reverted = ctx.load_child_word(f.third);
    bounds(&mut ctx, DataKind::Returndata, 63, 5);
    let dirty = ctx.b.constant(256, &[u64::MAX; 4]);
    ctx.b.assert_and(reverted, reverted, dirty);

    // The sibling reuses depth one. A partial write must not expose any
    // of the previously dirty word, including its untouched high bytes.
    ctx.enter(f.second, f.budget, f.child);
    let code = ctx.fetch(f.index);
    expect(ctx.b, code, 0x99);
    ctx.grow_memory(f.extent);
    let old = ctx.update_word(f.third, |b, w| {
        let (_, high) = b.apply(split, (w, 8));
        let byte = b.constant(8, &[0x5b]);
        b.apply(join, (byte, high))
    });
    expect(ctx.b, old, 0);
    let updated = ctx.load(f.third);
    expect(ctx.b, updated, 0x5b);
    ctx.push(updated);
    let top = ctx.pop();
    expect(ctx.b, top, 0x5b);
    let seventeen = word(ctx.b, 17);
    ctx.set(f.storage, seventeen);
    ctx.leave(Outcome::Success);
    let from_sibling = ctx.load_child_word(f.third);
    expect(ctx.b, from_sibling, 0x5b);
    let top = ctx.pop();
    expect(ctx.b, top, 0x42);
    let zero = ctx.b.constant(21, &[0]);
    let memory = ctx.load(zero);
    // Only the first two of the five revert bytes were copied (00 ff).
    expect(ctx.b, memory, 0xff00_0042);
    let remaining = ctx.settle(Outcome::Success);
    expect(b, remaining, 3_453);

    // Persistent state crosses the boundary. Transient state starts empty.
    let tx = b.constant(24, &[2]);
    let mut ctx = Context::begin(b, tx, f.first, f.gas, f.root);
    check_continuations(&mut ctx, &f);
    let current = ctx.get(f.storage);
    let fresh = ctx.get(f.local);
    expect(ctx.b, current, 17);
    expect(ctx.b, fresh, 0);
    let other = word(ctx.b, 99);
    ctx.set(f.storage, other);
    let original = ctx.original_storage(f.storage.account, f.storage.index);
    expect(ctx.b, original, 17);
    let gas = ctx.settle(Outcome::Fault);
    expect(b, gas, 0);

    b.close_code(f.first, f.index);
    let one = b.constant(32, &[1]);
    b.close_code(f.first, one);
    b.close_code(f.second, f.index);
    let final_value = b.close_slot(f.storage);
    let final_code = b.close_slot(f.binding);
    let reset = Table::Account.at(f.root.account, word(b, 4));
    let marker = b.close_slot(reset);
    expect(b, marker, 0);
    expect(b, final_value, 17);
    expect(b, final_code, 1);
    b.wtns_return([]);
}

fn range(ctx: &mut Context<Evm>, base: u64, length: u64) -> MemoryRange {
    let base = ctx.b.constant(26, &[base]);
    let length = ctx.b.constant(26, &[length]);
    ctx.paid_range(base, length)
}

fn bounds(ctx: &mut Context<Evm>, kind: DataKind, start: u64, len: u64) {
    let (base, size) = ctx.frame_bounds(kind);
    expect(ctx.b, base, start);
    expect(ctx.b, size, len);
}

fn status(ctx: &mut Context<Evm>, expected: u64) {
    let result = ctx.pop();
    expect(ctx.b, result, expected);
}

fn check_continuations(ctx: &mut Context<Evm>, f: &Fixture) {
    ctx.grow_memory(f.extent);
    let indexes = [0, 1, 2].map(|i| ctx.b.constant(21, &[i]));
    for i in indexes {
        let initial = ctx.b.constant(256, &[0xaaaa_aaaa_aaaa_aaaa; 4]);
        ctx.store(i, initial);
    }
    let input = range(ctx, 7, 34);
    let output = range(ctx, 30, 60);
    ctx.enter_call(f.second, f.budget, f.child, input, output);
    bounds(ctx, DataKind::Calldata, 7, 34);
    ctx.grow_memory(f.extent);
    for (i, byte) in indexes.into_iter().zip([0x11, 0x22, 0x33]) {
        let value = ctx.b.constant(256, &[u64::from_le_bytes([byte; 8]); 4]);
        ctx.store(i, value);
    }
    let bytes = range(ctx, 31, 35);
    ctx.leave_call(Outcome::Success, Some(bytes));
    status(ctx, 1);
    bounds(ctx, DataKind::Returndata, 31, 35);
    let mut expected = [0xaa; 96];
    expected[30] = 0x11;
    expected[31..63].fill(0x22);
    expected[63..65].fill(0x33);
    for (i, bytes) in indexes.into_iter().zip(expected.chunks_exact(32)) {
        let actual = ctx.load(i);
        let wanted = ctx.b.constant(256, &uint::from_bytes::<4>(bytes));
        ctx.b.assert_and(actual, actual, wanted);
    }

    // A zero-capacity destination still exposes the entire return buffer.
    let input = range(ctx, 0, 0);
    let output = range(ctx, 0, 0);
    ctx.enter_call(f.second, f.budget, f.child, input, output);
    ctx.grow_memory(f.extent);
    let bytes = range(ctx, 0, 32);
    ctx.leave_call(Outcome::Success, Some(bytes));
    status(ctx, 1);
    bounds(ctx, DataKind::Returndata, 0, 32);
    ctx.call_without_child(false);
    status(ctx, 0);
    bounds(ctx, DataKind::Returndata, 0, 0);
    ctx.enter_create(f.second, f.budget, f.child);
    ctx.grow_memory(f.extent);
    let reason = range(ctx, 1, 8);
    ctx.leave_create(Outcome::Revert, Some(reason));
    status(ctx, 0);
    bounds(ctx, DataKind::Returndata, 1, 8);
    let input = range(ctx, 0, 0);
    let output = range(ctx, 0, 32);
    ctx.enter_call(f.second, f.budget, f.child, input, output);
    ctx.leave_call(Outcome::Fault, None);
    status(ctx, 0);
    bounds(ctx, DataKind::Returndata, 0, 0);
    let gas = ctx.hot().gas();
    expect(ctx.b, gas, 197_964);
}

// Synthetic IDs exercise a shared continuation without implementing opcodes.
// The caller uses 63, while id!(resume) denotes the primary ID 8.
component_registry!(pub COMPONENTS: [
    root = 256, echo = 257, keccak = 258, message = 259, deploy = 260, deposit_fault = 261, deposit_success = 262,
    slot_refunds = 263,
    recreate = 264, destroy_created = 265, finalize_destroy = 266,
    second_deployment = 267, retained_contract = 268,
    resume = 8..=11, resume = 63, resume = 250..=255, ...evm::RESOURCES
]);

pub const PUBLIC_INPUTS: [u64; 3] = [3_474, 1, 0];

pub struct Target;
impl Target {
    /// Private (image, index) pairs exercise both kinds of catalogue step.
    pub fn with_catalog([gas, extent, flag]: [u64; 3]) -> [u64; 6] {
        [gas, extent, flag, 1 << 32, (1 << 32) | 1, 2 << 32]
    }
}

impl Program for Target {
    type Config = Evm;
    type State = Coordinator;
    type Inputs = [u64; 6];
    fn build() -> BuiltProgram {
        COMPONENTS.target(root::ID).build(&Evm).unwrap()
    }
    fn inputs() -> Self::Inputs {
        Self::with_catalog(PUBLIC_INPUTS)
    }
}

/// Isolated scheduled resource test. Account slots here are a fixed
/// catalogue. The block fixtures use the authenticated trie instead.
#[component(wtns_inputs=[64])]
pub fn message(b: &mut Builder<Evm>) {
    use evm::opcodes::gas;
    let src = b.constant(160, &[32, 0, 0]);
    let dst = b.constant(160, &[64, 0, 0]);
    let touched = b.constant(160, &[0x100, 0, 0]);
    let value = word(b, 7);
    let mut catalog = Catalog::default();
    let mut endpoints = Vec::new();
    for (addr, balance) in [(src, 19), (dst, 2)] {
        for (i, n) in [1, 0, balance, 42].into_iter().enumerate() {
            let key = Table::Account.at(addr, word(b, i as u64));
            let v = word(b, n);
            catalog.open(b, key, v);
            endpoints.push((key, v));
        }
    }
    let parent = FrameInfo {
        account: src,
        caller: src,
        value: word(b, 0),
        read_only: b.constant(1, &[0]),
    };
    let info = FrameInfo {
        account: dst,
        caller: src,
        value,
        read_only: parent.read_only,
    };
    let code = b.constant(32, &[1]);
    let tx = b.constant(24, &[1]);
    let budget = b.constant(32, &[100_000]);
    let mut ctx = Context::begin(b, tx, code, budget, parent);
    let extent = ctx.b.constant(21, &[2]);
    ctx.grow_memory(extent);
    let zero = ctx.b.constant(21, &[0]);
    let one = ctx.b.constant(21, &[1]);
    let guards = ctx.b.constant(256, &[0xaaaa_aaaa_aaaa_aaaa; 4]);
    ctx.store(zero, guards);
    ctx.store(one, guards);
    let public = ctx.b.wtns_input(0);
    let requested = ctx.b.apply(zero_ext_high, (public, 256));
    let paying = ctx.b.constant(1, &[1]);
    for (i, outcome) in [Outcome::Revert, Outcome::Success].into_iter().enumerate() {
        let warm = ctx.touch_account(dst);
        expect(ctx.b, warm, i as u64);
        let access = gas::access(ctx.b, warm);
        ctx.charge(access);
        let transfer = gas::transfer_cost(ctx.b, paying);
        ctx.charge(transfer);
        let account = ctx.account(dst);
        let dead = account.dead(ctx.b);
        let create = gas::new_account_cost(ctx.b, paying, dead);
        ctx.charge(create);
        let gas = gas::forward(ctx.b, ctx.hot().gas(), requested, paying);
        let input = range(&mut ctx, 1, 31);
        let output = range(&mut ctx, 31, 2);
        ctx.enter_call(code, gas, info, input, output);
        ctx.transfer_call_value(src, account, value);
        let balance = ctx.account(src).balance;
        expect(ctx.b, balance, 12);
        let warm = ctx.touch_account(touched);
        expect(ctx.b, warm, 0);
        let consumed = ctx.b.constant(32, &[100]);
        ctx.charge(consumed);
        ctx.grow_memory(extent);
        let data = ctx.b.constant(256, &[0x1111_1111_1111_1111; 4]);
        ctx.store(zero, data);
        ctx.store(one, data);
        let bytes = range(&mut ctx, 1, 35);
        ctx.leave_call(outcome, Some(bytes));
        status(&mut ctx, i as u64);
        bounds(&mut ctx, DataKind::Returndata, 1, 35);
        let after = ctx.account(dst);
        expect(ctx.b, after.balance, if i == 0 { 2 } else { 9 });
        let suffix = ctx.load(one);
        let expected = ctx.b.constant(
            256,
            &[
                0xaaaa_aaaa_aaaa_aa11,
                0xaaaa_aaaa_aaaa_aaaa,
                0xaaaa_aaaa_aaaa_aaaa,
                0xaaaa_aaaa_aaaa_aaaa,
            ],
        );
        ctx.b.assert_and(suffix, suffix, expected);
    }
    // A handler output buffer has no additional EVM expansion charge.
    let input = range(&mut ctx, 0, 0);
    let output = range(&mut ctx, 0, 0);
    let marker = ctx.b.constant(32, &[0]);
    let gas = ctx.b.constant(32, &[1]);
    ctx.enter_call(marker, gas, info, input, output);
    let n = ctx.b.constant(26, &[33]);
    let buffer = ctx.precompile_output(n);
    ctx.store(zero, guards);
    ctx.store(one, guards);
    expect(ctx.b, ctx.hot().gas(), 1);
    ctx.leave_call(Outcome::Success, Some(buffer));
    status(&mut ctx, 1);
    bounds(&mut ctx, DataKind::Returndata, 0, 33);
    let remaining = ctx.settle(Outcome::Revert);
    expect(
        b,
        remaining,
        100_000 - 6 - 2600 - 100 - 2 * (9000 + 106 - 2300),
    );
    for (slot, expected) in endpoints {
        let final_word = b.close_slot(slot);
        b.assert_and(final_word, final_word, expected);
    }
    b.wtns_return([]);
}

// Use the same fixed boundary at entry and settlement. The physical
// storage histories are disjoint even for the same account and slot.
fn deployment_keys(b: &mut B) -> Vec<(Slot, W)> {
    let from = b.constant(160, &[32, 0, 0]);
    let to = b.constant(160, &[33, 0, 0]);
    let zero = word(b, 0);
    let old = Table::Storage.at(to, zero);
    let fresh = Table::Fresh.at(to, zero);
    let mut keys = vec![(old, word(b, 11))];
    for (address, balance) in [(from, 70), (to, 8)] {
        for (i, v) in [1, 0, balance, 0, 0].into_iter().enumerate() {
            let key = Table::Account.at(address, word(b, i as u64));
            let value = if i == 3 {
                evm::account::empty_code_hash(b)
            } else {
                word(b, v)
            };
            keys.push((key, value));
        }
    }
    keys.push((fresh, zero));
    keys
}

/// Creation mark, prefunding, storage namespaces, init revert, deposit
/// fault and successful child followed by a parent revert.
#[component(wtns_inputs=[64])]
pub fn deploy(b: &mut Builder<Evm>) {
    let mut catalog = Catalog::default();
    for (k, v) in deployment_keys(b) {
        catalog.open(b, k, v);
    }
    let from = b.constant(160, &[32, 0, 0]);
    let to = b.constant(160, &[33, 0, 0]);
    let zero = word(b, 0);
    let old = Table::Storage.at(to, zero);
    let root = FrameInfo {
        account: from,
        caller: from,
        value: zero,
        read_only: b.constant(1, &[0]),
    };
    let code = b.constant(32, &[1]);
    let tx = b.constant(24, &[1]);
    let budget = b.constant(32, &[100000]);
    let mut ctx = Context::begin(b, tx, code, budget, root);
    let dirty = word(ctx.b, 19);
    ctx.set(old, dirty);
    attempt(&mut ctx, Outcome::Revert, 1);
    ctx.dispatch(id!(deposit_fault));
    b.wtns_return([]);
}

fn attempt(ctx: &mut Context<Evm>, outcome: Outcome, nonce: u64) {
    let b = &mut *ctx.b;
    let from = b.constant(160, &[32, 0, 0]);
    let to = b.constant(160, &[33, 0, 0]);
    let zero = word(b, 0);
    let old = Table::Storage.at(to, zero);
    let code = b.constant(32, &[1]);
    let child = FrameInfo {
        account: to,
        caller: from,
        value: word(b, 5),
        read_only: b.constant(1, &[0]),
    };
    let sender = ctx.account(from);
    ctx.creation_attempt(sender, to);
    let dest = ctx.account(to);
    let grant = ctx.b.constant(32, &[10000]);
    ctx.enter_create(code, grant, child);
    ctx.initialize_created(dest);
    let created = ctx.created_in_transaction(to);
    expect(ctx.b, created, 1);
    let init = ctx.account(to);
    expect(ctx.b, init.balance, 13);
    expect(ctx.b, init.nonce, 1);
    let current = ctx.get(old);
    expect(ctx.b, current, 0);
    let replacement = word(ctx.b, 99);
    ctx.set(old, replacement);
    let original = ctx.original_storage(to, zero);
    expect(ctx.b, original, 0);
    let data = if outcome == Outcome::Revert {
        let one = ctx.b.constant(21, &[1]);
        ctx.grow_memory(one);
        Some(range(ctx, 0, 3))
    } else {
        None
    };
    if outcome == Outcome::Success {
        // The direct fixture tests sealing. Isolate the fee and journal
        // here with the known Keccak digest of the one-byte STOP image.
        let len = word(ctx.b, 1);
        let (fee, oversized) = evm::opcodes::creation::deposit_quote(ctx.b, len);
        expect(ctx.b, oversized, 0);
        ctx.charge(fee);
        let code_hash = ctx.b.constant(
            256,
            &[
                0xff96a9e064bcc98a,
                0x6612f7b477d66591,
                0x36464229828f817d,
                0xbc36789e7a1e2814,
            ],
        );
        let k = Table::Account.at(to, word(ctx.b, 3));
        ctx.set(k, code_hash);
    }
    ctx.leave_create(outcome, data);
    let success = outcome == Outcome::Success;
    status(ctx, if success { 33 } else { 0 });
    bounds(
        ctx,
        DataKind::Returndata,
        0,
        if outcome == Outcome::Revert { 3 } else { 0 },
    );
    let creator = ctx.account(from);
    expect(ctx.b, creator.nonce, nonce);
    expect(ctx.b, creator.balance, if success { 65 } else { 70 });
    let current = ctx.get(old);
    expect(ctx.b, current, if success { 99 } else { 19 });
    let original = ctx.original_storage(to, zero);
    expect(ctx.b, original, if success { 0 } else { 11 });
}

#[component(wtns_inputs=evm::HOT_WIDTHS)]
pub fn deposit_fault(b: &mut Builder<Evm>) {
    let mut ctx = Context::receive(b);
    attempt(&mut ctx, Outcome::Fault, 2);
    ctx.dispatch(id!(deposit_success));
    b.wtns_return([]);
}

#[component(wtns_inputs=evm::HOT_WIDTHS)]
pub fn deposit_success(b: &mut Builder<Evm>) {
    let mut ctx = Context::receive(b);
    attempt(&mut ctx, Outcome::Success, 3);
    let remaining = ctx.settle(Outcome::Revert);
    expect(b, remaining, 100_000 - 3 - 10_000 - 200);
    for (k, v) in deployment_keys(b) {
        let after = b.close_slot(k);
        b.assert_and(after, after, v);
    }
    b.wtns_return([]);
}

// Price two writes to the same key through the real slot journal.
fn priced_write(ctx: &mut Context<Evm>, key: Slot, new: W) {
    let warm = ctx.touch_slot(key.account, key.index);
    let (original, current) = ctx.storage_values(key.account, key.index);
    let (charge, delta) = evm::opcodes::gas::sstore(ctx.b, original, current, new, warm);
    ctx.charge(charge);
    ctx.set(key, new);
    ctx.adjust_refund(delta);
}

/// Exercise the controller independently of opcode dispatch. The second
/// transaction takes a synthetic refund adjustment and calldata floor.
#[component(wtns_inputs = [64])]
pub fn slot_refunds(b: &mut Builder<Evm>) {
    let (delta, floor) = b.apply(split, (b.wtns_input(0), 32));
    let owner = b.constant(160, &[0; 3]);
    let zero = word(b, 0);
    let seven = word(b, 7);
    let key = Table::Storage.at(owner, zero);
    let marker = Table::Account.at(owner, word(b, 4));
    let mut catalogue = Catalog::default();
    catalogue.open(b, key, seven);
    catalogue.open(b, marker, zero);
    let frame = FrameInfo {
        account: owner,
        caller: owner,
        value: zero,
        read_only: b.constant(1, &[0]),
    };
    let code = b.constant(32, &[1]);
    let limit = b.constant(32, &[100_000]);
    let initial = b.constant(32, &[79_000]);
    let tx = b.constant(24, &[1]);
    let mut ctx = Context::begin(b, tx, code, initial, frame);
    // Warming the zero account must leave slot zero cold.
    ctx.touch_account(owner);
    priced_write(&mut ctx, key, zero);
    let remaining = ctx.hot().gas();
    expect(ctx.b, remaining, 74_000);
    let other_owner = ctx.b.constant(160, &[1, 0, 0]);
    let warm = ctx.touch_slot(other_owner, zero);
    expect(ctx.b, warm, 0);
    let credit = ctx.refund_counter();
    expect(ctx.b, credit, 4_800);

    let budget = ctx.b.constant(32, &[10_000]);
    ctx.enter(code, budget, frame);
    priced_write(&mut ctx, key, seven);
    let credit = ctx.refund_counter();
    expect(ctx.b, credit, 2_800);
    // A successful static grandchild can warm a new key. Its parent's
    // revert must undo that touch but preserve the root's earlier one.
    let other = ctx.b.constant(256, &[0, 0, 0, 1 << 63]);
    let read_only = ctx.b.constant(1, &[1]);
    let grant = ctx.b.constant(32, &[3_000]);
    ctx.enter(code, grant, FrameInfo { read_only, ..frame });
    let warm = ctx.touch_slot(owner, other);
    expect(ctx.b, warm, 0);
    ctx.leave(Outcome::Success);
    let warm = ctx.touch_slot(owner, other);
    expect(ctx.b, warm, 1);
    ctx.leave(Outcome::Revert);
    let warm = ctx.touch_slot(owner, other);
    expect(ctx.b, warm, 0);
    let warm = ctx.touch_slot(owner, zero);
    expect(ctx.b, warm, 1);
    let credit = ctx.refund_counter();
    expect(ctx.b, credit, 4_800);
    let base = ctx.b.constant(32, &[21_000]);
    let gas = ctx.settle_with_refund(Outcome::Revert, limit, base);
    expect(b, gas, 73_900);

    let tx = b.constant(24, &[2]);
    let initial = b.constant(32, &[78_996]);
    let mut ctx = Context::begin(b, tx, code, initial, frame);
    let warm = ctx.touch_slot(owner, zero);
    expect(ctx.b, warm, 0);
    let credit = ctx.refund_counter();
    expect(ctx.b, credit, 0);
    ctx.adjust_refund(delta);
    let returned = ctx.settle_with_refund(Outcome::Success, limit, floor);
    let after = b.close_slot(key);
    b.assert_and(after, after, seven);
    let reset = b.close_slot(marker);
    b.assert_and(reset, reset, zero);
    b.wtns_return([returned]);
}

fn lifecycle_frame(b: &mut B, owner: u64) -> FrameInfo {
    FrameInfo {
        account: b.constant(160, &[owner, 0, 0]),
        caller: b.constant(160, &[32, 0, 0]),
        value: word(b, 0),
        read_only: b.constant(1, &[0]),
    }
}

fn start_creation(ctx: &mut Context<Evm>) {
    let mut child = lifecycle_frame(ctx.b, 33);
    child.value = word(ctx.b, 5);
    let sender = ctx.account(child.caller);
    let destination = ctx.account(child.account);
    ctx.creation_attempt(sender, child.account);
    let gas = ctx.b.constant(32, &[50_000]);
    let code = ctx.b.constant(32, &[1]);
    ctx.enter_create(code, gas, child);
    ctx.initialize_created(destination);
}

fn lifecycle_slots(b: &mut B) -> [Slot; 2] {
    let owner = b.constant(160, &[33, 0, 0]);
    [0, 1].map(|i| Table::Storage.at(owner, word(b, i)))
}

fn extra_fresh(b: &mut B) -> Slot {
    let owner = b.constant(160, &[33, 0, 0]);
    Table::Fresh.at(owner, word(b, 1))
}

// The original storage contains 11. A deletion must never expose it
// again, nor leave either of the two newly written keys behind.
#[component(wtns_inputs=[64])]
pub fn recreate(b: &mut Builder<Evm>) {
    let mut catalog = Catalog::default();
    for (key, value) in deployment_keys(b) {
        catalog.open(b, key, value);
    }
    let extra = extra_fresh(b);
    let zero = word(b, 0);
    catalog.open(b, extra, zero);
    let flag = b.apply(zero_ext_high, (b.wtns_input(0), 256));
    let parent = lifecycle_frame(b, 32);
    let contract = lifecycle_frame(b, 33);
    let tx = b.constant(24, &[1]);
    let code = b.constant(32, &[1]);
    let gas = b.constant(32, &[200_000]);
    let grant = b.constant(32, &[50_000]);
    let child = b.constant(32, &[40_000]);
    let mut ctx = Context::begin(b, tx, code, gas, parent);
    start_creation(&mut ctx);
    let [a, b_key] = lifecycle_slots(ctx.b);
    for (slot, value) in [(a, 99), (a, 71), (b_key, 42)] {
        let data = word(ctx.b, value);
        ctx.set(slot, data);
    }
    ctx.leave_create(Outcome::Success, None);
    status(&mut ctx, 33);
    ctx.enter(code, grant, parent);
    ctx.push(flag);
    ctx.enter(code, child, contract);
    ctx.dispatch(id!(destroy_created));
    b.wtns_return([]);
}

#[component(wtns_inputs=evm::HOT_WIDTHS)]
pub fn destroy_created(b: &mut Builder<Evm>) {
    let beneficiary = b.constant(160, &[32, 0, 0]);
    let mut ctx = Context::receive(b);
    let ok = ctx.selfdestruct(beneficiary);
    ctx.leave(if ok { Outcome::Success } else { Outcome::Fault });
    ctx.dispatch(id!(finalize_destroy));
    b.wtns_return([]);
}

#[component(wtns_inputs=evm::HOT_WIDTHS)]
pub fn finalize_destroy(b: &mut Builder<Evm>) {
    let [a, _] = lifecycle_slots(b);
    let mut ctx = Context::receive(b);
    let owner = ctx.account(a.account);
    expect(ctx.b, owner.nonce, 1);
    expect(ctx.b, owner.balance, 0);
    let value = ctx.get(a);
    expect(ctx.b, value, 71);
    // A later write to the still-live contract is also discarded on deletion.
    let value = word(ctx.b, 77);
    ctx.set(a, value);
    let flag = ctx.pop();
    let (revert, high) = ctx.b.apply(split, (flag, 1));
    expect(ctx.b, high, 0);
    let outcome = if ctx.b.branch(revert) {
        Outcome::Revert
    } else {
        Outcome::Success
    };
    ctx.leave(outcome);
    ctx.settle(Outcome::Success);
    let root = lifecycle_frame(b, 32);
    let tx = b.constant(24, &[2]);
    let code = b.constant(32, &[1]);
    let gas = b.constant(32, &[100_000]);
    let next =
        rcs::dsl::build::helpers::select(b, revert, id!(retained_contract), id!(second_deployment));
    Context::begin(b, tx, code, gas, root).dispatch(next);
    b.wtns_return([]);
}

fn finish_lifecycle(b: &mut B, first: u64, second: u64) {
    for (key, _) in deployment_keys(b) {
        let value = b.close_slot(key);
        if key.table == Table::Fresh {
            expect(b, value, first);
        }
    }
    let extra = extra_fresh(b);
    let value = b.close_slot(extra);
    expect(b, value, second);
    b.wtns_return([]);
}

#[component(wtns_inputs=evm::HOT_WIDTHS)]
pub fn second_deployment(b: &mut Builder<Evm>) {
    let [a, other] = lifecycle_slots(b);
    let mut ctx = Context::receive(b);
    let owner = ctx.account(a.account);
    for v in [owner.present, owner.nonce, owner.balance, owner.code_hash] {
        expect(ctx.b, v, 0);
    }
    for key in [a, other] {
        let value = ctx.get(key);
        expect(ctx.b, value, 0);
    }
    start_creation(&mut ctx);
    let original = ctx.original_storage(a.account, a.index);
    expect(ctx.b, original, 0);
    let fresh = word(ctx.b, 123);
    ctx.set(a, fresh);
    ctx.leave_create(Outcome::Success, None);
    status(&mut ctx, 33);
    let created = ctx.created_in_transaction(a.account);
    expect(ctx.b, created, 1);
    ctx.settle(Outcome::Success);
    finish_lifecycle(b, 123, 0);
}

#[component(wtns_inputs=evm::HOT_WIDTHS)]
pub fn retained_contract(b: &mut Builder<Evm>) {
    let [a, other] = lifecycle_slots(b);
    let mut ctx = Context::receive(b);
    let owner = ctx.account(a.account);
    expect(ctx.b, owner.present, 1);
    expect(ctx.b, owner.balance, 13);
    expect(ctx.b, owner.nonce, 1);
    for (key, n) in [(a, 71), (other, 42)] {
        let value = ctx.get(key);
        expect(ctx.b, value, n);
    }
    let created = ctx.created_in_transaction(a.account);
    expect(ctx.b, created, 0);
    ctx.settle(Outcome::Success);
    finish_lifecycle(b, 71, 42);
}
