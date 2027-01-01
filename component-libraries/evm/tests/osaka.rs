//! Build the real registry, including its acceptance constraints. This
//! fixture only observes the final transfer. It never executes a DAG path.
use evm::{
    Context, Evm, HOT_WIDTHS, MemoryRange, OpcodeRunner, Outcome,
    bytes::copy,
    opcodes::{self, OPCODES, arithmetic},
};
use rcs::dsl::build::*;

use evm::EXECUTION as PREVIEW;
use std::{cell::RefCell, sync::LazyLock};

// Observation tags are outside the space used by this registry.
const NEXT: u64 = 1 << 32;
const FAULT: u64 = NEXT + 1;
const STOP: u64 = NEXT + 2;
const REVERT: u64 = NEXT + 3;

#[derive(Default)]
struct Observe<const FETCH: bool>(RefCell<Vec<usize>>);
type Inspect = Observe<false>;

impl<const FETCH: bool> Config for Observe<FETCH> {
    type Metadata = ();
    const COMPONENT_ID_BITS: usize = 64;
    const WORD_BITS: usize = 64;
    const FIELD_BITS: usize = 128;
}

impl<const FETCH: bool> CallConvention for Observe<FETCH> {
    fn accept(b: &mut Builder<Self>, ids: ComponentIds<'_>, args: &[AffineUN]) -> AffineUN {
        *b.config().0.borrow_mut() = ids.iter().collect();
        Evm::accept(b, ids, args)
    }
    fn call_tuple(
        b: &mut Builder<Self>,
        target: AffineUN,
        args: &[AffineUN],
        results: &[AffineUN],
    ) -> Vec<AffineUN> {
        Evm::call_tuple(b, target, args, results)
    }
}

impl OpcodeRunner for Inspect {
    fn next_at(mut ctx: Context<Self>, pc: AffineUN) {
        ctx.set_instruction(pc, ctx.hot().opcode());
        let target = ctx.b.constant(64, &[NEXT]);
        ctx.dispatch(target)
    }
    fn exit(ctx: Context<Self>, outcome: Outcome, output: Option<MemoryRange>) {
        if let Some(range) = output {
            assert_ne!(outcome, Outcome::Fault);
            assert_eq!((range.offset().bits(), range.byte_len().bits()), (256, 256));
        }
        let id = match outcome {
            Outcome::Success => STOP,
            Outcome::Revert => REVERT,
            Outcome::Fault => FAULT,
        };
        let target = ctx.b.constant(64, &[id]);
        ctx.dispatch(target)
    }
}

impl OpcodeRunner for Observe<true> {
    fn exit(_: Context<Self>, _: Outcome, _: Option<MemoryRange>) {
        unreachable!("only the successful fallthrough is previewed")
    }
}

#[test]
fn default_fetch_reads_seal_and_word_then_dispatches_once() {
    let c = PREVIEW
        .target(opcodes::jumpdest::ID)
        .preview(&Observe::<true>::default(), &[false])
        .unwrap();
    for side in &c.permutation {
        let [seal, word, call] = side.tuples.as_slice() else {
            panic!("expected two reads and one call")
        };
        for t in [seal, word] {
            assert!(
                t.iter()
                    .map(|x| x.expression.bits())
                    .eq([8, 32, 32, 64, 256, 32])
            );
        }
        assert_eq!(c.expression(seal[2].expression).constant, [0]);
        assert_eq!(seal[1].expression, word[1].expression);
        assert_eq!(
            c.expression(call[0].expression).constant,
            [u64::from(Evm::CALL_TAG)]
        );
        assert!(
            call.iter()
                .map(|x| x.expression.bits())
                .eq([8, 64, 64, 64, 64, 59])
        );
    }
}

fn path(id: &'static str, choices: &[bool], target: u64, counts: (usize, usize)) -> BuiltComponent {
    let fixture = Inspect::default();
    let c = PREVIEW.target(id).preview(&fixture, choices).unwrap();
    assert!(
        c.decisions()
            .iter()
            .map(|d| d.taken)
            .eq(choices.iter().copied())
    );
    let [left, right] = &c.permutation;
    assert_eq!(
        (left.tuples.len(), right.tuples.len()),
        counts,
        "{id} {choices:?}"
    );
    for side in [left, right] {
        let call = side.tuples.last().unwrap();
        assert!(
            call.iter()
                .map(|x| x.expression.bits())
                .eq([8, 64].into_iter().chain(HOT_WIDTHS))
        );
        assert_eq!(
            c.expression(call[0].expression).constant,
            [u64::from(Evm::CALL_TAG)]
        );
    }
    let send = left.tuples.last().unwrap();
    assert_eq!(
        c.expression(send[1].expression).constant,
        [target],
        "{id} {choices:?}"
    );
    c
}

fn faults(id: &'static str) {
    path(id, &[true], FAULT, (1, 1));
    path(id, &[false, true], FAULT, (1, 1));
}

// Reconstruct the choice sequence independently by scanning bits from high to low.
fn choices(bytes: &[u8], op: u8) -> Vec<bool> {
    let mut candidates = bytes.to_vec();
    let mut path = vec![false, false];
    for bit in (0..8).rev() {
        let mask = 1 << bit;
        if candidates.iter().any(|x| (x ^ op) & mask != 0) {
            path.push(op & mask != 0);
            candidates.retain(|x| (x ^ op) & mask == 0);
        }
    }
    assert_eq!(candidates, [op]);
    path
}

static BUILT: LazyLock<BuiltProgram> = LazyLock::new(|| {
    PREVIEW
        .target(opcodes::stop::ID)
        .build(&Inspect::default())
        .unwrap()
});

#[test]
fn every_opcode_path_links_with_the_shared_workers() {
    // Exercise planning and emission as well as preview. In particular,
    // returning helpers and custom ports must coexist with aliased opcodes.
    assert!(!BUILT.emit_wg1::<Inspect>().is_empty());
    assert!(!BUILT.emit_wg2().is_empty());
}

#[test]
fn registry_covers_all_osaka_bytes_and_one_shared_invalid_handler() {
    let mut assigned = [None; 256];
    for id in OPCODES.symbols::<{ OPCODES.len() }>() {
        let fixture = Inspect::default();
        let path: &[bool] = if matches!(id, opcodes::stop::ID | opcodes::invalid::ID) {
            &[]
        } else {
            &[true]
        };
        PREVIEW.target(id).preview(&fixture, path).unwrap();
        for byte in fixture.0.into_inner() {
            assert!(assigned[byte].replace(id).is_none());
        }
    }
    for (byte, handler) in assigned.into_iter().enumerate() {
        let defined = matches!(
            byte,
            0x00..=0x0b | 0x10..=0x1e | 0x20 | 0x30..=0x4a | 0x50..=0x9f
                | 0xa0..=0xa4 | 0xf0..=0xf5 | 0xfa | 0xfd | 0xff
        );
        if matches!(byte, 0x32 | 0x3a | 0x41..=0x46 | 0x48 | 0x4a) {
            assert_eq!(handler, Some(opcodes::environment::scalar::ID));
        }
        if matches!(byte, 0x31 | 0x3b | 0x3f) {
            assert_eq!(handler, Some(opcodes::external::inspect::ID));
        }
        assert_eq!(handler == Some(opcodes::invalid::ID), !defined, "{byte:#x}");
        assert!(handler.is_some(), "unregistered byte {byte:#x}");
        if byte == 0x54 {
            assert_eq!(handler, Some(opcodes::sload::ID));
        }
        if byte == 0x55 {
            assert_eq!(handler, Some(opcodes::sstore::ID));
        }
        if matches!(byte, 0x37 | 0x39 | 0x3e | 0x5e) {
            assert_eq!(handler, Some(opcodes::copy::ID));
        }
        if (0x60..=0x7f).contains(&byte) {
            assert_eq!(handler, Some(opcodes::push::ID));
        }
        if (0x80..=0x8f).contains(&byte) {
            assert_eq!(handler, Some(opcodes::dup::ID));
        }
        if (0x90..=0x9f).contains(&byte) {
            assert_eq!(handler, Some(opcodes::swap::ID));
        }
    }
}

// A lookahead decision by itself would leave all aliases valid.
// Check the full-byte equality emitted at the selected leaf.
fn assert_opcode(c: &BuiltComponent, byte: u8) {
    assert!(
        c.boolean
            .rows
            .iter()
            .any(|[a, b, z]| a.expression == b.expression
                && a.expression.bits() == 8
                && c.expression(z.expression).constant == [u64::from(byte)])
    );
}

#[test]
fn keccak_checks_the_full_gas_path_before_calling_the_sponge() {
    let id = opcodes::keccak256::ID;
    faults(id);
    let fee = path(id, &[false, false, false], FAULT, (3, 3));
    check_result_slot(&fee, 1, false);
    let invalid = path(id, &[false, false, true, false], FAULT, (3, 3));
    check_result_slot(&invalid, 1, false);
    for small in [true, false] {
        let failure = path(
            id,
            &[false, false, true, true, true, small, true],
            FAULT,
            (3, 3),
        );
        check_result_slot(&failure, 1, false);
        let success = path(
            id,
            &[false, false, true, true, true, small, false],
            NEXT,
            (4, 4),
        );
        check_result_slot(&success, 1, true);
    }
    let c = path(id, &[false, false, true, true, false], NEXT, (4, 4));
    check_result_slot(&c, 1, true);
    let reply = &c.permutation[1].tuples[2];
    assert!(
        reply
            .iter()
            .map(|x| x.expression.bits())
            .eq([8, 64, 40, 256])
    );
}

#[test]
fn arithmetic_and_read_paths() {
    for (id, bytes) in [
        (
            arithmetic::binary::ID,
            &[
                0x01, 0x03, 0x10, 0x11, 0x12, 0x13, 0x14, 0x16, 0x17, 0x18, 0x1a, 0x1b, 0x1c, 0x1d,
            ][..],
        ),
        (arithmetic::unary::ID, &[0x15, 0x19]),
        (
            opcodes::read::ID,
            &[0x30, 0x33, 0x34, 0x36, 0x38, 0x3d, 0x58, 0x59, 0x5a, 0x5f],
        ),
    ] {
        faults(id);
        for &byte in bytes {
            let count = if id == arithmetic::unary::ID || (0x58..=0x5f).contains(&byte) {
                2
            } else {
                3
            };
            let prefix = choices(bytes, byte);
            // A shift also selects a distance range. Inspect all leaves
            // below this opcode, including saturation above 255.
            let mut seen = false;
            for (i, c) in BUILT.components.iter().enumerate() {
                if BUILT.component_symbol(i) != id {
                    continue;
                }
                let decisions: Vec<_> = c.decisions().iter().map(|d| d.taken).collect();
                if decisions.starts_with(&prefix) {
                    let c = path(id, &decisions, NEXT, (count, count));
                    assert_opcode(&c, byte);
                    if id != opcodes::read::ID {
                        check_result_slot(&c, count - 2, true);
                    }
                    seen = true;
                }
            }
            assert!(seen, "missing opcode {byte:#x}");
        }
    }
    for (id, count) in [(arithmetic::signextend::ID, 3), (arithmetic::clz::ID, 2)] {
        faults(id);
        let c = path(id, &[false, false], NEXT, (count, count));
        check_result_slot(&c, count - 2, true);
    }
}

// Custom tuples carry a dense component index. Resolve it independently
// of the ordinary dispatch IDs, which include the byte aliases.
fn multiplication_port() -> u64 {
    BUILT
        .components
        .iter()
        .position(|c| c.custom() == Some(CustomComponent::Mul256))
        .unwrap() as u64
}

#[test]
fn product_and_modular_paths_use_only_the_required_full_width_ports() {
    let port = multiplication_port();
    let check = |id, choices: &[bool], ordinary, products| {
        let c = path(id, choices, NEXT, (ordinary + products, ordinary));
        check_result_slot(&c, ordinary - 2, true);
        let mut count = 0;
        for tuple in &c.permutation[0].tuples {
            if tuple[0].expression.bits() == 64 {
                assert!(
                    tuple
                        .iter()
                        .map(|x| x.expression.bits())
                        .eq([64, 64, 512, 512])
                );
                assert_eq!(c.expression(tuple[0].expression).constant, [0]);
                assert_eq!(c.expression(tuple[1].expression).constant, [port]);
                count += 1;
            }
        }
        assert_eq!(count, products);
    };
    let product = arithmetic::product::ID;
    faults(product);
    let ops = &[0x02, 0x04, 0x05, 0x06, 0x07];
    for &op in ops {
        let mut route = choices(ops, op);
        if op != 0x02 {
            route.push(true);
            check(product, &route, 3, 0);
            *route.last_mut().unwrap() = false;
        }
        check(product, &route, 3, 1);
    }
    let modular = arithmetic::modular::ID;
    faults(modular);
    check(modular, &[false, false, true], 4, 0);
    check(modular, &[false, false, false, false], 4, 1);
    check(modular, &[false, false, false, true, false], 4, 2);
    check(modular, &[false, false, false, true, true], 4, 3);
}

#[test]
fn exp_spends_one_ticket_and_forwards_it_unchanged_to_the_reply() {
    let exp = arithmetic::exp::ID;
    path(exp, &[true], FAULT, (1, 1));
    let failure = path(exp, &[false, true], FAULT, (3, 3));
    check_result_slot(&failure, 1, false);
    let caller = path(exp, &[false, false], NEXT, (4, 4));
    check_result_slot(&caller, 1, true);
    let preview = |id| {
        PREVIEW
            .target(id)
            .preview(&Inspect::default(), &[])
            .unwrap()
    };
    let step = preview(arithmetic::power::ID);
    let exit = preview(arithmetic::power_done::ID);
    assert_eq!(step.permutation.each_ref().map(|s| s.tuples.len()), [2, 1]);
    assert_eq!(exit.permutation.each_ref().map(|s| s.tuples.len()), [1, 1]);
    let check = |c: &BuiltComponent, side: usize, i: usize, reply: bool| {
        let msg = &c.permutation[side].tuples[i];
        let tag = if reply { 2 } else { u64::from(Evm::CALL_TAG) };
        assert_eq!(c.expression(msg[0].expression).constant, [tag]);
        let mut widths = vec![8, 64];
        if reply {
            widths.extend([40, 256]);
        } else {
            widths.extend(arithmetic::POWER_INPUTS);
        }
        assert!(msg.iter().map(|x| x.expression.bits()).eq(widths));
        msg[if reply { 1 } else { msg.len() - 1 }].expression
    };
    // The exponent slot stays open until the reply supplies its new value.
    // The ticket is independent of the first call's target.
    assert_eq!(check(&caller, 0, 1, false), check(&caller, 1, 2, true));
    assert_eq!(check(&step, 1, 0, false), check(&step, 0, 1, false));
    assert_eq!(check(&exit, 1, 0, false), check(&exit, 0, 0, true));
    let mul = &step.permutation[0].tuples[0];
    assert_eq!(
        step.expression(mul[1].expression).constant,
        [multiplication_port()]
    );
    let inputs: Vec<_> = exit.witnesses().collect();
    let mut w = vec![0; exit.witness.stride_words];
    assert!(exit.satisfies(&w));
    for bit in 0..9 {
        let pos = exit.witness.bit_offset(inputs[3].location, bit);
        w[pos / 64] ^= 1 << (pos % 64);
        assert!(!exit.satisfies(&w));
        w[pos / 64] ^= 1 << (pos % 64);
    }
}

#[test]
fn stack_control_and_transient_storage() {
    path(opcodes::stop::ID, &[], STOP, (1, 1));
    path(opcodes::invalid::ID, &[], FAULT, (1, 1));
    path(opcodes::jumpdest::ID, &[false], NEXT, (1, 1));
    path(opcodes::jumpdest::ID, &[true], FAULT, (1, 1));
    faults(opcodes::pop::ID);
    path(opcodes::pop::ID, &[false, false], NEXT, (1, 1));
    faults(opcodes::swap::ID);
    let swap = path(opcodes::swap::ID, &[false, false], NEXT, (3, 3));
    check_stack_updates(&swap, [1, 0].into_iter());
    faults(opcodes::dup::ID);
    path(opcodes::dup::ID, &[false, false, true], FAULT, (1, 1));
    let dup = path(opcodes::dup::ID, &[false, false, false], NEXT, (3, 3));
    check_stack_updates(&dup, [0, 0].into_iter());
    faults(opcodes::tload::ID);
    let load = path(opcodes::tload::ID, &[false, false], NEXT, (4, 4));
    check_result_slot(&load, 0, true);
    check_owner_step(&load, 0, 2);
    faults(opcodes::tstore::ID);
    path(opcodes::tstore::ID, &[false, false, true], FAULT, (1, 1));
    let store = path(opcodes::tstore::ID, &[false, false, false], NEXT, (7, 6));
    check_stack_updates(&store, 0..2);
    check_owner_step(&store, 2, 0);
}

// The frame owner and a stack slot have distinct history keys.
fn check_owner_step(c: &BuiltComponent, owner: usize, stack: usize) {
    let sent = &c.permutation[0].tuples;
    assert_eq!(c.expression(sent[owner][0].expression).constant, [4]);
    assert_eq!(sent[owner][2].expression, sent[stack][3].expression);
}

#[test]
fn persistent_storage_journals_only_warmth_until_charged() {
    let load = opcodes::sload::ID;
    let store = opcodes::sstore::ID;
    path(load, &[true], FAULT, (1, 1));
    // Static, sentry and underflow faults never touch the slot.
    faults(store);
    path(store, &[false, false, true], FAULT, (1, 1));

    for (id, checks) in [(load, 1), (store, 3)] {
        for out_of_gas in [true, false] {
            let mut choices = vec![false; checks];
            choices.push(out_of_gas);
            let c = transfer(id, &choices, Some(if out_of_gas { FAULT } else { NEXT }));
            let sent = &c.permutation[0].tuples;
            let key = c.permutation[1].tuples[0][4].expression;
            // SLOAD keeps its operand open while reading the account.
            let owner = if id == load {
                check_result_slot(&c, 0, !out_of_gas);
                check_owner_step(&c, 0, sent.len() - 2);
                sent[0][3].expression
            } else {
                check_stack_updates(&c, 0..2);
                check_owner_step(&c, 2, 0);
                sent[2][3].expression
            };
            let undo: Vec<_> = sent
                .iter()
                .filter(|t| c.expression(t[0].expression).constant == [11])
                .collect();
            let wrote = id == store && !out_of_gas;
            // A paid SSTORE also journals the word, two cache fields and refund.
            assert_eq!(undo.len(), if wrote { 5 } else { 1 });
            for row in undo.iter().take(4) {
                assert_eq!(row[4].expression, owner);
                assert_eq!(row[5].expression, key);
            }
            if out_of_gas {
                continue;
            }
            let mut slots = sent
                .iter()
                .filter(|t| c.expression(t[0].expression).constant == [8]);
            if id == store {
                let new = sent[1][4].expression; // second pop
                assert!(slots.any(|t| t[2].expression == owner
                    && t[3].expression == key
                    && t[5].expression == new));
            } else {
                let read = slots.next_back().unwrap();
                assert_eq!(read[2].expression, owner);
                assert_eq!(read[3].expression, key);
                assert_eq!(read[5].expression, sent[sent.len() - 2][4].expression); // result
            }
        }
    }
}

// Each slot advances exactly once at the same step. For each slot in
// read order, sources identifies the old word that should end up there.
fn check_stack_updates(c: &BuiltComponent, sources: impl ExactSizeIterator<Item = usize>) {
    let [sent, received] = &c.permutation;
    let reads = &received.tuples[..sources.len()];
    let writes = &sent.tuples[..sources.len()];
    for (i, source) in sources.enumerate() {
        let addr = reads[i][2].expression;
        assert!(reads[..i].iter().all(|t| t[2].expression != addr));
        let new = writes.iter().find(|t| t[2].expression == addr).unwrap();
        assert_eq!(c.expression(new[0].expression).constant, [5]); // Scratch
        assert_eq!(new[3].expression, writes[0][3].expression);
        assert_eq!(new[4].expression, reads[source][4].expression);
    }
}

#[test]
fn copy_paths_share_gas_checks_and_call_only_the_selected_source() {
    let id = opcodes::copy::ID;
    faults(id);
    // Per-word gas failure follows the three pops, before any source access.
    path(id, &[false, false, false], FAULT, (4, 4));
    let ops = &[0x37, 0x39, 0x3e, 0x5e];
    for (byte, worker) in [
        (0x37, copy::calldata_step::ID),
        (0x39, copy::image_step::ID),
        (0x3e, copy::returndata_step::ID),
        (0x5e, copy::mcopy_step::ID),
    ] {
        let worker = PREVIEW.id(rcs::dsl::registry::ComponentId::new(worker));
        let mut route = choices(ops, byte);
        route.insert(2, true); // per-word gas paid
        let memory = byte == 0x5e;
        // CODECOPY resolves the header only if a worker will run.
        let n = if memory { 4 } else { 5 };
        let no_copy = n - usize::from(byte == 0x39);
        if byte == 0x3e {
            // Even an empty return slice must pass the source check first.
            route.push(false);
            let c = path(id, &route, FAULT, (n, n));
            assert_opcode(&c, byte);
            *route.last_mut().unwrap() = true;
        }
        route.push(false); // expansion failed
        let c = path(id, &route, FAULT, (no_copy, no_copy));
        assert_opcode(&c, byte);
        *route.last_mut().unwrap() = true;
        for small in [true, false] {
            let mut paid = route.clone();
            paid.extend([true, small, true]);
            path(id, &paid, FAULT, (no_copy, no_copy));
            *paid.last_mut().unwrap() = false;
            // Only MCOPY can still skip the transfer after expansion,
            // by reading and writing the same range.
            if memory {
                let mut same = paid.clone();
                same.push(false);
                path(id, &same, NEXT, (n, n));
                paid.push(true);
            }
            path(id, &paid, NEXT, (n + 1, n + 1));
        }
        route.push(false); // already paid
        // MCOPY branches on nonempty and distinct. Views branch on empty.
        route.push(!memory);
        let c = path(id, &route, NEXT, (no_copy, no_copy));
        assert_opcode(&c, byte);
        *route.last_mut().unwrap() = memory;
        let c = path(id, &route, NEXT, (n + 1, n + 1));
        assert_opcode(&c, byte);
        check_stack_updates(&c, 0..3);
        let request = &c.permutation[0].tuples[n - 1];
        let reply = &c.permutation[1].tuples[n - 1];
        assert_eq!(
            c.expression(request[0].expression).constant,
            [u64::from(Evm::CALL_TAG)]
        );
        assert_eq!(
            c.expression(request[1].expression).constant,
            [worker as u64]
        );
        let source = if memory { [26, 1] } else { [32, 32] };
        let mut layout = vec![8, 64];
        layout.extend(if memory || byte == 0x39 {
            [21, 40, 10]
        } else {
            [64, 64, 59]
        });
        layout.extend([26, 26, 26, source[0], source[1]]);
        if byte == 0x39 {
            // Pass the same image that supplied the logical length.
            let seal = &c.permutation[0].tuples[3];
            assert_eq!(request[10].expression, seal[1].expression);
            assert_eq!(c.expression(seal[2].expression).constant, [0]);
            layout.push(32);
        }
        layout.extend([64, 40]);
        assert!(request.iter().map(|x| x.expression.bits()).eq(layout));
        assert_eq!(request[6].expression, request[7].expression); // total == remaining
        assert!(reply.iter().map(|x| x.expression.bits()).eq([8, 64, 40]));
        assert_eq!(c.expression(reply[0].expression).constant, [2]);
        assert_eq!(request[request.len() - 2].expression, reply[1].expression);
    }
}

// The deepest operand and result share a slot. A late fault closes the
// original read without replacing its value.
fn check_result_slot(c: &BuiltComponent, index: usize, success: bool) {
    let [sent, received] = &c.permutation;
    let old = &received.tuples[index];
    let new = &sent.tuples[sent.tuples.len() - 2];
    if index != 0 {
        check_stack_updates(c, 0..index);
        assert_eq!(new[3].expression, sent.tuples[0][3].expression);
        assert!(
            received.tuples[..index]
                .iter()
                .all(|arg| arg[2].expression != old[2].expression)
        );
    }
    for access in [old, new] {
        assert!(
            access
                .iter()
                .map(|v| v.expression.bits())
                .eq([8, 24, 32, 40, 256])
        );
        assert_eq!(c.expression(access[0].expression).constant, [5]); // Scratch
    }
    assert_eq!(old[1].expression, new[1].expression); // transaction
    assert_eq!(old[2].expression, new[2].expression); // address
    assert_ne!(old[3].expression, new[3].expression); // step
    assert_eq!(old[4].expression != new[4].expression, success);
}

#[test]
fn block_data_access_resolves_the_backing_store_once() {
    use evm::block::runner::{BLOCK, Osaka};

    for (source, read) in [
        (&[false][..], [8, 24, 32, 40, 256]),   // parent RAM
        (&[true, false], [8, 32, 32, 64, 256]), // signed transaction ROM
    ] {
        for (window, words) in [
            (&[false][..], 0),                 // outside
            (&[true, false, true], 1),         // full aligned
            (&[true, false, false, false], 2), // full unaligned
            (&[true, false, false, true], 2),
            (&[true, true, false, true], 1), // partial aligned
            (&[true, true, false, false, false], 1), // partial unaligned
            (&[true, true, false, false, true], 1),
            (&[true, true, true, false], 2), // partial across two words
            (&[true, true, true, true], 2),
        ] {
            let path = [&[false, false][..], source, window].concat();
            let c = BLOCK
                .target(opcodes::calldata_load::ID)
                .preview(&Osaka, &path)
                .unwrap();
            check_result_slot(&c, 0, true);
            // One stack update, one frame or metadata access, backing words
            // and dispatch. The stack write follows the backing reads.
            for (side, first) in [(&c.permutation[0], 1), (&c.permutation[1], 2)] {
                assert_eq!(side.tuples.len(), 3 + words);
                for access in &side.tuples[first..first + words] {
                    assert!(access.iter().map(|v| v.expression.bits()).eq(read));
                }
            }
        }
    }

    let worker = BLOCK.id(rcs::dsl::registry::ComponentId::new(copy::frame_step::ID));
    let mut tags = Vec::new();
    for byte in [0x37, 0x3e] {
        let mut path = choices(&[0x37, 0x39, 0x3e, 0x5e], byte);
        path.insert(2, true); // per-word gas paid
        path.push(byte == 0x3e); // parent calldata or valid return slice
        path.extend([true, false, false]); // nonempty and already paid
        let c = BLOCK
            .target(opcodes::copy::ID)
            .preview(&Osaka, &path)
            .unwrap();
        let sent = &c.permutation[0].tuples;
        assert_eq!(sent.len(), 6); // three pops, frame, worker, dispatch
        // A read advances only this view's clock. The backing handle and
        // byte interval stay together and the frame key must be unchanged.
        let previous = &c.permutation[1].tuples[3];
        let current = &sent[3];
        for view in [previous, current] {
            assert!(
                view.iter()
                    .map(|v| v.expression.bits())
                    .eq([8, 64, 40, 113])
            );
        }
        let tag = &c.expression(current[0].expression).constant;
        assert_eq!(tag, &c.expression(previous[0].expression).constant);
        tags.push(tag[0]);
        assert_eq!(current[1].expression, previous[1].expression);
        assert_ne!(current[2].expression, previous[2].expression);
        assert_eq!(current[3].expression, previous[3].expression);
        let request = &sent[4];
        assert_eq!(
            c.expression(request[1].expression).constant,
            [worker as u64]
        );
        assert!(
            request
                .iter()
                .map(|v| v.expression.bits())
                .eq([8, 64, 21, 40, 10, 26, 26, 26, 32, 32, 10, 61, 64, 40,])
        );
    }
    assert_ne!(tags[0], tags[1]); // calldata and returndata have separate histories
}

#[test]
fn byte_accesses_include_implicit_helper_decisions() {
    for id in [
        opcodes::mload::ID,
        opcodes::store::ID,
        opcodes::calldata_load::ID,
    ] {
        faults(id);
    }
    let mload = opcodes::mload::ID;
    let store = opcodes::store::ID;
    let input = opcodes::calldata_load::ID;
    // Stack and base gas succeed. The store's third decision selects MSTORE.
    for (id, prefix, n) in [
        (mload, &[false, false][..], 2),
        (store, &[false, false, false], 3),
    ] {
        for failure in [
            &[false][..],
            &[true, true, true, true],
            &[true, true, false, true],
        ] {
            let c = path(id, &[prefix, failure].concat(), FAULT, (n, n));
            if id == mload {
                check_result_slot(&c, 0, false);
            }
        }
        for aligned in [true, false] {
            let n = n + if aligned { 1 } else { 2 };
            let size = |access: &[bool], fees| {
                let mut choices = [prefix, access].concat();
                if id == mload && !aligned {
                    choices.push(false);
                }
                let c = path(id, &choices, NEXT, (n, n));
                if id == mload {
                    check_result_slot(&c, 0, true);
                }
                assert_eq!(
                    c.scopes()
                        .iter()
                        .filter(|s| s.helper == "evm::memory::word_growth_cost")
                        .count(),
                    fees
                );
                c.boolean.layout.bits
            };
            let prepaid = size(&[true, false, aligned], 0);
            let small = size(&[true, true, true, false, aligned], 1);
            let large = size(&[true, true, false, false, aligned], 1);
            assert!(prepaid < small && small < large);
        }
    }
    path(input, &[false, false, false], NEXT, (3, 3));
    for (full, tail, n) in [
        (&[false, true][..], &[true, false, true][..], 5),
        (&[false, false, false], &[true, true, false], 7),
        (&[false, false, true], &[true, true, true], 7),
    ] {
        let check = |suffix: &[bool]| {
            path(
                input,
                &[&[false, false, true][..], suffix].concat(),
                NEXT,
                (n, n),
            )
        };
        assert!(check(full).boolean.layout.bits < check(tail).boolean.layout.bits);
    }
    let byte = path(store, &[false, false, true, true, false], NEXT, (4, 4));
    check_stack_updates(&byte, 0..2);
    path(store, &[false, false, true, false], FAULT, (3, 3));
    path(opcodes::finish::ID, &[true], FAULT, (1, 1));
    for bit in [true, false] {
        let failure = path(opcodes::finish::ID, &[false, bit, false], FAULT, (3, 3));
        check_stack_updates(&failure, 0..2);
        let success = path(
            opcodes::finish::ID,
            &[false, bit, true, false],
            if bit { REVERT } else { STOP },
            (3, 3),
        );
        check_stack_updates(&success, 0..2);
    }
}

#[test]
fn push_width_and_jump_decisions() {
    let push = opcodes::push::ID;
    faults(push);
    let bytes: Vec<_> = (0x60..=0x7f).collect();
    for &op in &bytes {
        // Seal, one or two word slots, stack push, dispatch.
        let n = if op == 0x60 { 4 } else { 5 };
        let c = path(push, &choices(&bytes, op), NEXT, (n, n));
        assert_opcode(&c, op);
    }
    let jump = opcodes::jump::ID;
    let jumpi = opcodes::jumpi::ID;
    faults(jump);
    faults(jumpi);
    // Untaken JUMPI only pops the operands and falls through. No lookup.
    let fallthrough = path(jumpi, &[false, false, true], NEXT, (3, 3));
    check_stack_updates(&fallthrough, 0..2);
    for (valid, target) in [(false, FAULT), (true, NEXT)] {
        let taken = path(jump, &[false, false, valid], target, (4, 4));
        check_stack_updates(&taken, 0..1);
        let taken = path(jumpi, &[false, false, false, valid], target, (5, 5));
        check_stack_updates(&taken, 0..2);
    }
}

fn transfer(id: &'static str, choices: &[bool], target: Option<u64>) -> BuiltComponent {
    let c = PREVIEW
        .target(id)
        .preview(&Inspect::default(), choices)
        .unwrap();
    let call = c.permutation[0].tuples.last().unwrap();
    assert!(
        call.iter()
            .map(|x| x.expression.bits())
            .eq([8, 64, 64, 64, 64, 59])
    );
    assert_eq!(
        c.expression(call[0].expression).constant,
        [u64::from(Evm::CALL_TAG)]
    );
    if let Some(id) = target {
        assert_eq!(
            c.expression(call[1].expression).constant,
            [id],
            "{choices:?}"
        );
    } else {
        assert!(!c.expression(call[1].expression).terms.is_empty());
    }
    c
}

#[test]
fn call_expansion_prices_the_union_once() {
    let quote = |choices: &[bool], fees| {
        let c = PREVIEW
            .target(opcodes::gas::call_expansion::ID)
            .preview(&Inspect::default(), choices)
            .unwrap();
        assert!(c.permutation[0].tuples.is_empty());
        assert_eq!(c.permutation[1].tuples.len(), 1);
        assert!(
            c.permutation[1].tuples[0]
                .iter()
                .map(|v| v.expression.bits())
                .eq([8, 64, 21, 21, 21, 21, 34])
        );
        assert_eq!(
            c.scopes()
                .iter()
                .filter(|s| s.helper == "evm::memory::word_growth_cost")
                .count(),
            fees
        );
        c.boolean.layout.bits
    };
    let prepaid = quote(&[false], 0);
    let small = quote(&[true, true], 1);
    let large = quote(&[true, false], 1);
    assert!(prepaid < small && small < large);
}

#[test]
fn call_previews_keep_delegation_and_direct_precompiles_distinct() {
    use opcodes::message::*;
    for id in [call::ID, callcode::ID, delegatecall::ID, staticcall::ID] {
        let plain = id == call::ID;
        let value = plain || id == callcode::ID;
        let mut p = vec![false];
        transfer(id, &[true], Some(FAULT));
        if plain {
            transfer(id, &[false, true], Some(FAULT));
            p.push(false);
        }
        for success in [true, false] {
            // Joint memory expansion, then access and transfer fee.
            p.push(!success);
            transfer(id, &p, Some(FAULT));
            *p.last_mut().unwrap() = success;
        }
        let mut no_gas = p.clone();
        no_gas.extend([false, false, true, true]); // second access
        transfer(id, &no_gas, Some(FAULT));
        for (route, target) in [
            (&[true][..], None), // direct
            (&[false, true], Some(STOP)),
            (&[false, false, false], Some(NEXT)),
            (&[false, false, true, false, true], Some(STOP)), // delegated to precompile
            (&[false, false, true, false, false, true], Some(STOP)),
            (&[false, false, true, false, false, false], Some(NEXT)),
        ] {
            let mut path = p.clone();
            path.extend(route);
            if plain {
                // Only CALL can also pay for a new account.
                path.push(true);
                transfer(id, &path, Some(FAULT));
                *path.last_mut().unwrap() = false;
            }
            path.push(false);
            transfer(id, &path, Some(NEXT)); // failed depth or balance
            *path.last_mut().unwrap() = true;
            if plain {
                path.push(false);
                transfer(id, &path, target); // zero or alias
                *path.last_mut().unwrap() = true;
            }
            let c = transfer(id, &path, target);
            let count = if value { 7 } else { 6 };
            check_stack_updates(&c, 0..count);
        }
    }
}

#[test]
fn all_precompile_addresses_resolve_to_distinct_execution_handlers() {
    use rcs::dsl::registry::ComponentId;
    let mut ids = std::collections::BTreeSet::new();
    for which in evm::Precompile::ALL {
        let id = PREVIEW.id(ComponentId::new(which.handler()));
        assert!(id > 255 && ids.insert(id), "{which:?} assigned {id}");
    }
}

#[test]
fn create_previews_isolate_attempt_and_child_writes() {
    use opcodes::creation::{create, create2};
    for id in [create::ID, create2::ID] {
        let mut p = Vec::new();
        // Stack, write permission, base gas, init size, word charge, expansion.
        for good in [false, false, false, false, true, true] {
            p.push(!good);
            transfer(id, &p, Some(FAULT));
            *p.last_mut().unwrap() = good;
        }
        p.push(false); // already paid
        for (attempt, effects) in [
            (&[false][..], &[][..]),     // insufficient balance, depth or nonce
            (&[true, false], &[11, 11]), // collision after warmth + increment
            (&[true, true], &[11, 11, 3, 11, 11, 11, 11, 11, 11]), // checkpoint then child writes
        ] {
            let c = transfer(id, &[&p[..], attempt].concat(), Some(NEXT));
            let count = if id == create2::ID { 4 } else { 3 };
            check_stack_updates(&c, 0..count);
            let sent: Vec<_> = c.permutation[0]
                .tuples
                .iter()
                .filter_map(|t| {
                    let tag = c.expression(t[0].expression).constant[0];
                    matches!(tag, 3 | 11).then_some(tag)
                })
                .collect();
            assert_eq!(sent, effects);
        }
    }
}

#[test]
fn external_queries_share_guards_and_only_load_code_for_size() {
    use opcodes::external::*;
    for id in [inspect::ID, selfbalance::ID, extcodecopy::ID] {
        transfer(id, &[true], Some(FAULT)); // stack
        let fee = transfer(id, &[false, true], Some(FAULT));
        if id == inspect::ID {
            check_result_slot(&fee, 0, false);
        }
    }
    let sends = |c: &BuiltComponent, tag| {
        c.permutation[0]
            .tuples
            .iter()
            .filter(|t| c.expression(t[0].expression).constant == [tag])
            .count()
    };
    let own = transfer(selfbalance::ID, &[false, false], Some(NEXT));
    assert_eq!(sends(&own, 8), 1); // balance only, no warmth mutation
    let ops = [0x31, 0x3b, 0x3f];
    for (op, extra, fields, load) in [
        (0x31, &[][..], 1, 0),
        (0x3b, &[true], 2, 0),
        (0x3b, &[false], 2, 1),
        (0x3f, &[], 4, 0),
    ] {
        let mut path = choices(&ops, op);
        path.extend_from_slice(extra);
        let c = transfer(inspect::ID, &path, Some(NEXT));
        assert_opcode(&c, op);
        check_result_slot(&c, 0, true);
        assert_eq!(sends(&c, 8), 1 + fields); // warmth plus accessed account fields
        assert_eq!(sends(&c, 1), 1 + load);
    }
    for (rest, target, calls) in [
        (&[false][..], FAULT, 0),                           // per-word charge
        (&[true, false], FAULT, 0),                         // expansion
        (&[true, true, false, true], NEXT, 0),              // no bytes
        (&[true, true, false, false, true], NEXT, 1),       // zero-fill only
        (&[true, true, false, false, false], NEXT, 2),      // authenticate image and copy
        (&[true, true, true, true, false, false], NEXT, 2), // small growth
        (&[true, true, true, false, false, true], NEXT, 1), // large growth, empty image
    ] {
        let c = transfer(
            extcodecopy::ID,
            &[&[false, false][..], rest].concat(),
            Some(target),
        );
        check_stack_updates(&c, 0..4);
        assert_eq!(sends(&c, 1), 1 + calls);
        assert_eq!(sends(&c, 8), if calls == 0 { 1 } else { 3 });
    }
}

#[test]
fn environment_reads_only_index_in_bounds() {
    use opcodes::environment::{blobhash, blockhash, scalar};
    faults(scalar::ID);
    for block in [false, true] {
        path(scalar::ID, &[false, false, block], NEXT, (3, 3));
    }
    for id in [blockhash::ID, blobhash::ID] {
        faults(id);
        for (valid, count) in [(false, 3), (true, 4)] {
            let c = path(id, &[false, false, valid], NEXT, (count, count));
            check_result_slot(&c, 0, true);
        }
    }
}

#[test]
fn logs_share_static_stack_and_expansion_guards() {
    let id = opcodes::log::ID;
    transfer(id, &[true], Some(FAULT));
    transfer(id, &[false, true], Some(FAULT));
    transfer(id, &[false, false, false], Some(FAULT));
    let ops = [0xa0, 0xa1, 0xa2, 0xa3, 0xa4];
    for op in ops {
        let mut path = choices(&ops, op);
        path.splice(2..2, [true, false]); // valid, prepaid
        // Empty and nonempty payloads share the opcode path. The log
        // worker decides how many data words to read.
        for (tail, target) in [(&[true][..], FAULT), (&[false][..], NEXT)] {
            let c = transfer(id, &[&path[..], tail].concat(), Some(target));
            assert_opcode(&c, op);
            let topics = if target == NEXT { op - 0xa0 } else { 0 };
            check_stack_updates(&c, 0..2 + usize::from(topics));
        }
    }
}

#[test]
fn destruction_halts_on_every_path() {
    let id = opcodes::external::selfdestruct::ID;
    transfer(id, &[true], Some(FAULT));
    transfer(id, &[false, true], Some(FAULT));
    // Access fee, then the fee for a new account.
    transfer(id, &[false, false, true], Some(FAULT));
    transfer(id, &[false, false, false, true], Some(FAULT));
    for transfer_value in [false, true] {
        transfer(
            id,
            &[false, false, false, false, transfer_value, false],
            Some(STOP),
        );
        for alias in [false, true] {
            transfer(
                id,
                &[false, false, false, false, transfer_value, true, alias],
                Some(STOP),
            );
        }
    }
}
