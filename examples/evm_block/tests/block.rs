//! Assemble the expected headers with Alloy and ordinary Rust hashes.
//! The guest receives no intermediate state root, gas total or receipt.
#[path = "../../common/evm.rs"]
mod checks;
#[path = "../fixtures.rs"]
mod fixtures;

use alloy_primitives::{Address, B256, U256, address, keccak256};
use alloy_rlp::encode;
use alloy_trie::{
    EMPTY_ROOT_HASH, TrieAccount,
    root::{ordered_trie_root_encoded, storage_root_unhashed},
};
use evm::block::{self, ExecutionWitness, Input};
use fixtures::*;
use rcs::dsl::build::BuiltProgram;

const REVERTER: Address = Address::repeat_byte(0x14);
const BEACON: Address = address!("000F3df6D732807Ef1319fB7B8bB8522d0Beac02");
const HISTORY: Address = address!("0000F90827F1C53a10cb7A02335B175320002935");
const STORE: Address = Address::repeat_byte(0x15);
const UNREAD: Address = Address::repeat_byte(0x19);
const DELEGATOR: Address = Address::repeat_byte(0x1a);

#[derive(Debug, Clone, Copy, PartialEq)]
enum Case {
    Empty,
    System,
    Requests,
    Mainnet,
    BlobLimit,
    Authorization,
    Environment(u32),
    Messages,
    Deployment,
    PushStackLimit,
    StorageReset,
    FaultThenCall,
    NestedRevert,
    InstructionFetch,
    InstructionGas,
    MemoryGas,
    RangeGas,
    DataWindows,
    Unaffordable(Access),
}
/// Accesses that run out of gas before UNREAD may be loaded.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Access {
    Call,
    CallCode,
    Delegation,
    SelfDestruct,
}
#[derive(Debug, Clone, Copy, PartialEq)]
enum Alter {
    None,
    History,
    Transactions,
    Receipts,
    Gas,
    BlobGas,
    State,
    Bloom,
    Requests,
    Withdrawals,
}

// All PCs are byte offsets into the original image. PUSH32 reads bytes 17..49,
// while CODECOPY reads 0..32, including opcodes and part of the same payload.
#[rustfmt::skip]
const FETCH_CODE: &[u8; 64] = &[
    0x60, 4, 0x56, 0xfe, 0x5b, // jump over INVALID to JUMPDEST at PC 4
    0x58, 0x60, 5, 0x18,       // PC XOR 5 must be zero
    0x64, 1, 0, 0, 0, 3, 0x57, // untaken JUMPI ignores a garbage destination
    0x7f, // PUSH32
    0x5b, 0xfe, 0x7f, 0x03, 0x04, 0x05, 0x06, 0x07,
    0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x5b,
    0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
    0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0xff,
    0x5f, 0x55,                     // SSTORE(0, immediate)
    0x60, 32, 0x60, 0, 0x5f, 0x39, // CODECOPY(0, 0, 32)
    0x5f, 0x51, 0x60, 1, 0x55,     // SSTORE(1, MLOAD(0))
    0x61, 0x5b,                     // truncated PUSH2, then implicit STOP
];
const HIGH_JUMP: Address = Address::repeat_byte(0x16);
const PAST_END: Address = Address::repeat_byte(0x17);

const JUMPER: Address = Address::repeat_byte(0x18);
// Each pair calls the same image at the exact fee and one gas short.
// PUSH2 first succeeds, then faults. JUMPDEST first faults, then succeeds.
const INSTRUCTION_GAS: [(Address, u64, bool); 4] = [
    (STORE, 3, true),
    (STORE, 2, false),
    (JUMPER, 3 + 8, false),
    (JUMPER, 3 + 8 + 1, true),
];

// Visit every possible low byte of the old word count for each increment.
// GAS snapshots check the individual debits. Checking only the final total
// could let adjacent rounding errors cancel.
fn growth_sweep(delta: u64) -> (Vec<u8>, u64) {
    let price = |w: u64| 3 * w + w * w / 512;
    let bytes = |n: u64| u16::try_from(n).unwrap().to_be_bytes();
    let mut code = Vec::new();
    let mut end = 0;
    for i in 0..256 {
        // The stride is coprime to 256 and accommodates the five-word fallback.
        let old = 5 * i + 1;
        end = old + delta;
        let [hi, lo] = bytes(32 * (old - 1));
        code.extend([0x5f, 0x61, hi, lo, 0x52]); // MSTORE up to old
        code.push(0x5a); // GAS
        let [hi, lo] = bytes(32 * (end - 1) - i % 32);
        if i & 32 == 0 {
            code.extend([0x61, hi, lo, 0x51, 0x50]); // MLOAD, POP
        } else {
            code.extend([0x5f, 0x61, hi, lo, 0x52]); // MSTORE
        }
        // The measured sequence costs 8 gas plus expansion plus the second GAS.
        let [hi, lo] = bytes(10 + price(end) - price(old));
        // SWAP1, SUB and XOR leave zero on success. PC 0 is not a JUMPDEST.
        code.extend([0x5a, 0x90, 0x03, 0x61, hi, lo, 0x18, 0x5f, 0x57]);
    }
    code.push(0);
    (code, 256 * (8 + 2 + 8 + 2 + 24) + price(end))
}

fn memory_gas(state: &mut Prestate) -> Vec<(Address, u64, bool)> {
    let mut calls = Vec::new();
    // Pay for 22 words first. Extending to 23 crosses the first quadratic
    // step, so that last word costs four gas.
    for op in [0x51, 0x52] {
        for (offset, fee) in [
            (U256::from(672), Some(0)),         // last aligned word
            (U256::from(671), Some(0)),         // spans the last two paid words
            (U256::from(704), Some(4)),         // first unpaid word
            (U256::from(673), Some(4)),         // one byte beyond the paid range
            (U256::from(800), Some(13)),        // 22 to 26 words
            (U256::from(769), Some(13)),        // unaligned, still four more words
            (U256::from(832), Some(16)),        // 22 to 27, full-width fallback
            (U256::from(801), Some(16)),        // unaligned fallback
            (U256::from(8864), Some(918)),      // 256 more words
            (U256::from(47_428_544), None),     // fee = 2^32 + 2255
            (U256::from((1 << 26) - 63), None), // rounding carry
            (U256::from(1) << 255, None),       // nonzero high bits, low address zero
            (U256::MAX, None),                  // a full-width addition would wrap
        ] {
            let to = Address::repeat_byte(0x20 + calls.len() as u8);
            // MSTORE(672, 42), optional value for MSTORE, PUSH32 offset, op, STOP.
            let mut code = vec![0x60, 42, 0x61, 2, 0xa0, 0x52];
            let mut base = 3 + 3 + 3 + 66 + 3 + 3;
            if op == 0x52 {
                code.push(0x5f);
                base += 2;
            }
            code.push(0x7f);
            code.extend(offset.to_be_bytes::<32>());
            code.extend([op, 0]);
            state.install(to, &code);
            if let Some(fee) = fee {
                calls.push((to, base + fee, true));
                calls.push((to, base + fee - 1, false));
            } else {
                // Enough for the low bits of the oversized fee or a truncated offset.
                calls.push((to, base + 3000, false));
            }
        }
    }
    for delta in 1..=5 {
        let to = Address::repeat_byte(0x20 + calls.len() as u8);
        let (code, gas) = growth_sweep(delta);
        state.install(to, &code);
        calls.push((to, gas, true));
    }
    // The unaligned write ends just before the previous low byte. Check
    // both views of the data and MSIZE, faulting on any mismatch.
    #[rustfmt::skip]
    let overlap = [
        0x60, 0x11, 0x60, 32, 0x52,       // MSTORE(32, 0x11)
        0x60, 0x22, 0x60, 31, 0x52,       // MSTORE(31, 0x22)
        0x60, 32, 0x51, 0x61, 0x22, 0x11, 0x18, // MLOAD(32) XOR 0x2211
        0x60, 31, 0x51, 0x60, 0x22, 0x18, 0x17, // OR (MLOAD(31) XOR 0x22)
        0x59, 0x60, 64, 0x18, 0x17,       // OR (MSIZE XOR 64)
        0x5f, 0x57, 0,                    // PC 0 is not a JUMPDEST
    ];
    state.install(STORE, &overlap);
    calls.push((STORE, (9 + 6) + 9 + 12 + 15 + 11 + 12, true));

    // Use four fresh words per lane. The initial load grows memory and must
    // read zero. The first store stays inside that range, the second grows it.
    // Read back both patterns without growth. A nonzero check jumps to PC 0
    // (PUSH2), which faults. Expansion telescopes to the final 128 words.
    let mut code = Vec::new();
    for lane in 0..32u16 {
        let start = lane * 128 + lane;
        let [hi, lo] = start.to_be_bytes();
        code.extend([0x61, hi, lo, 0x51, 0x5f, 0x57]); // 18 gas
        for offset in [start, start + 64] {
            let [hi, lo] = offset.to_be_bytes();
            code.push(0x7f);
            code.extend(1u8..=32);
            code.extend([0x61, hi, lo, 0x52]); // 9 gas including PUSH32
            code.extend([0x61, hi, lo, 0x51, 0x7f]);
            code.extend(1u8..=32);
            code.extend([0x18, 0x5f, 0x57]); // 24 gas for the read and check
        }
    }
    code.push(0);
    let sweep = Address::repeat_byte(0x19);
    state.install(sweep, &code);
    let gas = 32 * (18 + 2 * (9 + 24)) + 3 * 128 + 128 * 128 / 512;
    calls.push((sweep, gas, true));
    calls
}

fn range_gas(state: &mut Prestate) -> Vec<(Address, u64, bool)> {
    let mut calls = Vec::new();
    let price = |words: u64| 3 * words + words * words / 512;
    // Arguments are listed in pop order. Use PUSH32 even for zero so every
    // operand has the same cost and high-bit cases use the very same setup.
    let mut check = |op: u8, args: &[U256], cost: u64, words: Option<u64>| {
        let to = Address::repeat_byte(0x20 + u8::try_from(calls.len()).unwrap());
        // Pay for 22 words, immediately below the first quadratic step.
        let mut code = vec![0x60, 42, 0x61, 2, 0xa0, 0x52];
        for value in args.iter().rev() {
            code.push(0x7f);
            code.extend(value.to_be_bytes::<32>());
        }
        code.push(op);
        let base = 9 + 3 * args.len() as u64 + cost;
        if let Some(words) = words {
            let mut gas = base + price(words);
            if matches!(op, 0xf1 | 0xf2 | 0xf4 | 0xfa) {
                // Assert success and MSIZE. Jumping to PC 0 would fault.
                let [hi, lo] = u16::try_from(32 * words).unwrap().to_be_bytes();
                code.extend([0x15, 0x5f, 0x57, 0x59, 0x61, hi, lo, 0x18, 0x5f, 0x57]);
                gas += (3 + 2 + 10) + (2 + 3 + 3 + 2 + 10);
            }
            calls.push((to, gas, true));
            calls.push((to, gas - 1, false));
        } else {
            // Enough to cover the cost if an invalid range were truncated.
            calls.push((to, base + 3000, false));
        }
        code.push(0);
        state.install(to, &code);
    };
    let n = U256::from;
    let z = U256::ZERO;
    let high = U256::from(1) << 255;
    let max = U256::MAX;
    for (offset, end) in [(703, 22), (704, 23), (831, 26), (832, 27)] {
        check(0x53, &[n(offset), z], 3, Some(end)); // MSTORE8
    }
    check(0x53, &[max, z], 3, None);
    // Overlap in both directions, identical ranges, and either end farther.
    for (dst, src, end) in [
        (703, 672, 23),
        (672, 703, 23),
        (800, 800, 26),
        (801, 0, 27),
        (0, 801, 27),
    ] {
        check(0x5e, &[n(dst), n(src), n(32)], 6, Some(end));
    }
    check(0x5e, &[max, high, z], 3, Some(22));
    check(0x5e, &[z, high, n(1)], 6, None);
    for op in [0x37, 0x39] {
        // CALLDATACOPY, CODECOPY
        check(op, &[max, z, z], 3, Some(22));
        check(op, &[n(800), z, n(32)], 6, Some(26));
        check(op, &[n(801), z, n(32)], 6, Some(27));
    }
    check(0x3e, &[max, z, z], 3, Some(22)); // RETURNDATACOPY
    check(0x3e, &[z, n(1), z], 3, None); // invalid even with zero length
    check(0x3e, &[z, n(1) << 32, z], 3, None); // low offset alone would fit
    check(0x3e, &[z, max, n(1)], 6, None); // wrapping the end would give zero
    // Neither the word charge nor the memory limit may silently drop a
    // high length bit. Each transaction has gas for the truncated case.
    for op in [0x37, 0x39, 0x3e, 0x5e] {
        check(op, &[z, z, n(1) << 37], 3, None);
    }
    // Here the full word charge succeeds. The remaining bit at position
    // 26 still exceeds the memory limit and must reach the range check.
    check(0x37, &[z, z, n(1) << 26], 3 + 3 * (1 << 21), None);
    check(0x20, &[n(800), n(32)], 36, Some(26)); // KECCAK256
    check(0xf3, &[max, z], 0, Some(22)); // RETURN
    check(0xf3, &[n(801), n(32)], 0, Some(27));
    for (offset, size) in [
        (high, n(1)),
        (z, high),
        (max, n(2)),
        (n((1 << 26) - 33), n(2)),
        (n((1 << 26) - 1), n(1)),
    ] {
        check(0xf3, &[offset, size], 0, None);
    }
    // Call the warm identity precompile with zero value. Both ends grow,
    // just one grows, or the empty range ignores all 256 offset bits.
    let gas = n(1000);
    let id = n(4);
    let charge = 100 + 15 + 3; // warm call and one word of input
    check(
        0xf1,
        &[gas, id, z, n(704), n(32), n(800), n(32)],
        charge,
        Some(26),
    );
    check(
        0xf2,
        &[gas, id, z, n(801), n(32), n(704), n(32)],
        charge,
        Some(27),
    );
    check(0xf4, &[gas, id, n(672), n(32), max, z], charge, Some(22));
    check(0xfa, &[gas, id, max, z, n(704), n(1)], 115, Some(23));
    check(0xfa, &[gas, id, max, z, high, z], 115, Some(22));
    check(0xfa, &[gas, id, high, n(1), z, z], charge, None);
    check(0xfa, &[gas, id, z, z, max, n(1)], 115, None);
    calls
}

// The same bytes live in a signed envelope and at offset five in caller RAM.
// Both have nonzero bytes after the logical end. A mismatch jumps to PC zero
// (a PUSH, not a JUMPDEST), so the signed transaction must fail.
fn data_windows(state: &mut Prestate, data: &[u8]) -> Vec<(Address, u64, bool)> {
    fn check(code: &mut Vec<u8>, op: u8, bytes: &[u8], offset: usize) -> u64 {
        let mut word = [0; 32];
        let len = (bytes.len() - offset).min(32);
        word[..len].copy_from_slice(&bytes[offset..offset + len]);
        code.extend([0x60, offset as u8, op, 0x7f]);
        code.extend(word);
        code.extend([0x18, 0x5f, 0x57]); // XOR, PUSH0, JUMPI
        3 + 3 + 3 + 3 + 2 + 10
    }
    fn copy(code: &mut Vec<u8>, op: u8, dst: u8, src: u8, len: u8) -> u64 {
        code.extend([0x60, len, 0x60, src, 0x60, dst, op]);
        3 * 3 + 3 + 3 * u64::from(len).div_ceil(32)
    }
    fn check_ram(code: &mut Vec<u8>, bytes: &[u8; 192]) -> u64 {
        (0..192)
            .step_by(32)
            .map(|i| check(code, 0x51, bytes, i))
            .sum()
    }
    let mut root = Vec::new();
    let mut gas = 0;
    assert_eq!(data.len(), 165);
    for i in (0..32).chain(133..=165) {
        gas += check(&mut root, 0x35, data, i);
    }
    root.push(0x7f);
    root.extend([0xff; 32]);
    root.extend([0x35, 0x5f, 0x57]); // CALLDATALOAD(2²⁵⁶ − 1) == 0
    gas += 3 + 3 + 2 + 10;
    let mut child = root.clone();
    let mut child_gas = gas;
    // Overrun the source deliberately. The final 27 bytes must be zero.
    child_gas += copy(&mut child, 0x37, 0, 0, 192) + 6 * 3;
    let mut memory = [0; 192];
    memory[..data.len()].copy_from_slice(data);
    child_gas += check_ram(&mut child, &memory);
    // A partial first word and a fully padded second fragment both overwrite
    // nonzero RAM. The input starts at lane five in the caller's frame.
    child_gas += copy(&mut child, 0x37, 20, 160, 17);
    memory[20..25].copy_from_slice(&data[160..]);
    memory[25..37].fill(0);
    child_gas += check_ram(&mut child, &memory);
    // The live prefix crosses the destination boundary. Then a fully
    // padded copy must clear both sides without changing either neighbor.
    child_gas += copy(&mut child, 0x37, 29, 160, 17);
    memory[29..34].copy_from_slice(&data[160..]);
    memory[34..46].fill(0);
    child_gas += check_ram(&mut child, &memory);
    child_gas += copy(&mut child, 0x37, 31, 165, 32);
    memory[31..63].fill(0);
    child_gas += check_ram(&mut child, &memory);
    // The parent view starts at byte five. Source 59 aligns to byte 64.
    // Only 106 bytes remain, with unrelated bytes after them in RAM.
    child_gas += copy(&mut child, 0x37, 0, 59, 128);
    memory[..106].copy_from_slice(&data[59..]);
    memory[106..128].fill(0);
    child_gas += check_ram(&mut child, &memory);
    // Overlap in both directions, including a two-word source fragment.
    for (dst, src, len) in [(1, 0, 127), (0, 1, 127), (30, 31, 3), (31, 30, 3)] {
        child_gas += copy(&mut child, 0x5e, dst, src, len);
        let [dst, src, len] = [dst, src, len].map(usize::from);
        memory.copy_within(src..src + len, dst);
        child_gas += check_ram(&mut child, &memory);
    }
    child_gas += copy(&mut child, 0x37, 0, 0, 165);
    child.extend([0x60, 0xee, 0x60, 165, 0x53, 0x60, 165, 0x60, 0, 0xfd]);
    child_gas += 9 + 6; // MSTORE8 just past the view, REVERT(0, 165)
    state.install(JUMPER, &child);

    root.push(0x7f);
    root.extend([0xaa; 32]);
    root.extend([0x60, 160, 0x52]);
    gas += 9 + 6 * 3;
    gas += copy(&mut root, 0x37, 5, 0, 165);
    let mut memory = [0; 192];
    memory[160..].fill(0xaa);
    memory[5..170].copy_from_slice(data);
    gas += check_ram(&mut root, &memory);
    root.extend([0x5f, 0x5f, 0x60, 165, 0x60, 5, 0x73]);
    root.extend(JUMPER.as_slice());
    root.extend([0x5a, 0xfa, 0x5f, 0x57]); // STATICCALL must return zero
    gas += 15 + 2600 + child_gas + 12;

    // Reverted bytes remain readable. Check the entire destination including
    // both preserved ends after an aligned and then an unaligned copy.
    for (dst, src, len) in [(0, 0, 165), (1, 2, 156), (2, 157, 8), (0, 165, 0)] {
        gas += copy(&mut root, 0x3e, dst, src, len);
        let [dst, src, len] = [dst, src, len].map(usize::from);
        memory[dst..dst + len].copy_from_slice(&data[src..src + len]);
        gas += check_ram(&mut root, &memory);
    }
    // At the same depth, a successful identity call replaces the longer
    // reverted view. Its input straddles a word in the parent's RAM.
    root.extend([
        0x5f, 0x5f, 0x60, 17, 0x60, 158, 0x60, 4, 0x5a, 0xfa, 0x15, 0x5f, 0x57,
    ]);
    gas += 15 + 100 + 18 + 15;
    root.extend([0x3d, 0x60, 17, 0x18, 0x5f, 0x57]); // RETURNDATASIZE == 17
    gas += 2 + 3 + 3 + 2 + 10;
    gas += copy(&mut root, 0x3e, 31, 0, 17);
    memory.copy_within(158..175, 31);
    gas += check_ram(&mut root, &memory);
    gas += check(&mut root, 0x35, data, 13); // original input still live
    state.install(STORE, &root);
    gas += 16 * data.len() as u64;
    // One byte at the new end would have fit the previous buffer. Leave
    // enough gas that reusing it or zero-padding the copy would succeed.
    copy(&mut root, 0x3e, 0, 17, 1);
    state.install(REVERTER, &root);
    vec![(STORE, gas, true), (REVERTER, gas + 100, false)]
}

/// Each access is cold and stops short of the gas needed to load UNREAD.
fn unaffordable(state: &mut Prestate, access: Access) -> Vec<(Address, u64, bool)> {
    state.install(UNREAD, &[0]);
    let mut delegation = vec![0xef, 1, 0];
    delegation.extend(UNREAD.as_slice());
    state.install(DELEGATOR, &delegation);
    let target = match access {
        Access::Delegation => DELEGATOR,
        _ => UNREAD,
    };
    let (mut code, opcode, gas) = match access {
        // Loading the beneficiary takes 5000 + 2600 after the push.
        Access::SelfDestruct => (vec![], 0xff, 3 + 7000),
        // The pushes cost 16. Loading the target takes 9000 + 2600, and
        // a delegate another 2600.
        _ => {
            let code = vec![0x5f, 0x5f, 0x5f, 0x5f, 0x60, 1];
            match access {
                Access::CallCode => (code, 0xf2, 16 + 10_000),
                Access::Delegation => (code, 0xf1, 16 + 12_000),
                _ => (code, 0xf1, 16 + 10_000),
            }
        }
    };
    code.push(0x73);
    code.extend(target.as_slice());
    if access != Access::SelfDestruct {
        code.push(0x5f);
    }
    code.extend([opcode, 0]);
    state.install(STORE, &code);
    vec![(STORE, gas, false)]
}

fn fixture(case: Case, alter: Alter) -> Input {
    match alter {
        Alter::None => {}
        Alter::History => assert_eq!(case, Case::Environment(256)),
        _ => assert_eq!(case, Case::Messages),
    }
    match case {
        Case::System => return system_fixture(),
        Case::Requests => return request_fixture(),
        Case::Mainnet => return mainnet_fixture(),
        Case::BlobLimit => return blob_limit_fixture(),
        _ => {}
    }
    let (key, sender) = fixture_sender();
    let mut state = Prestate::new();
    let payload: Vec<u8> = (1..=165).collect();
    let mut exact_gas = Vec::new();
    if case != Case::Empty {
        if case == Case::FaultThenCall {
            // No prelude contracts. RUN reaches the first signed envelope
            // synchronously. Dirty storage and memory, then hit INVALID.
            state.install(REVERTER, &[0x60, 1, 0x5f, 0x55, 0x60, 2, 0x5f, 0x52, 0xfe]);
            state.install(LOGGER, &[0x5f, 0x5f, 0xa0, 0]);
        } else {
            state.install(BEACON, &[0x5f, 0x35, 0x5f, 0x55, 0]);
            state.install(HISTORY, &[0x5f, 0x5f, 0xfd]);
        }
        if case == Case::InstructionGas {
            // STOP after each target makes success depend on the final charge.
            state.install(STORE, &[0x61, 0x12, 0x34, 0]);
            state.install(JUMPER, &[0x60, 3, 0x56, 0x5b, 0]);
            exact_gas.extend(INSTRUCTION_GAS);
        } else if case == Case::MemoryGas {
            exact_gas = memory_gas(&mut state);
        } else if case == Case::RangeGas {
            exact_gas = range_gas(&mut state);
        } else if case == Case::DataWindows {
            exact_gas = data_windows(&mut state, &payload);
        } else if let Case::Unaffordable(access) = case {
            exact_gas = unaffordable(&mut state, access);
        }
        if case == Case::InstructionFetch {
            state.install(STORE, FETCH_CODE);
            // The same JUMP and byte 0x5b at PC 4, this time inside PUSH1.
            state.install(REVERTER, &[0x60, 4, 0x56, 0x60, 0x5b, 0]);
            // Taken JUMPI to 2^32 + 9. Its low 32 bits point to a real JUMPDEST.
            state.install(HIGH_JUMP, &[0x60, 1, 0x64, 1, 0, 0, 0, 9, 0x57, 0x5b, 0]);
            // A jump to the first byte past the end must fault, even though
            // reaching the same offset by fallthrough would execute STOP.
            state.install(PAST_END, &[0x60, 3, 0x56]);
        }
        if case == Case::NestedRevert {
            // The signed call sends 7 wei. The zero-value self-CALL enters the
            // child with the same storage and a separate memory.
            #[rustfmt::skip]
            const CODE: &[u8] = &[
                0x34, 0x15, 0x60, 0x34, 0x57, // if CALLVALUE == 0, jump to child
                0x60, 1, 0x5f, 0x55,          // SSTORE(0, 1)
                0x60, 42, 0x5f, 0x52,         // MSTORE(0, 42)
                0x60, 32, 0x60, 32, 0x5f, 0x5f, 0x5f, 0x30, 0x61, 0x80, 0, 0xf1,
                // CALL must return 0. OR in each mismatch and revert on any error.
                0x5f, 0x54, 0x60, 1, 0x18, 0x17,  // SLOAD(0) == 1
                0x5f, 0x51, 0x60, 42, 0x18, 0x17, // MLOAD(0) == 42
                0x60, 32, 0x51, 0x60, 2, 0x18, 0x17, // MLOAD(32) == 2
                0x60, 0x30, 0x57, 0,          // JUMPI to failure, otherwise STOP
                0x5b, 0x5f, 0x5f, 0xfd,       // 0x30: revert
                0x5b, 0x60, 2, 0x5f, 0x55,    // 0x34: child SSTORE(0, 2)
                0x5f, 0x54, 0x5f, 0x52,       // MSTORE(0, SLOAD(0))
                0x60, 32, 0x5f, 0xfd,         // REVERT with the child's word
            ];
            state.install(STORE, CODE);
            state.install(LOGGER, &[0x5f, 0x5f, 0xa0, 0]);
        }
        if case == Case::PushStackLimit {
            // Net growth of 32 words per lap. On lap 32 PUSH1 42 fills
            // slot 1023 and the previously successful PUSH1 0 must fault.
            let mut code = vec![0x5b]; // JUMPDEST at PC 0
            code.extend([0x5f; 31]);
            code.extend([0x60, 42, 0x60, 0, 0x56]);
            state.install(REVERTER, &code);
        }
        if let Case::Environment(distance) = case {
            // Store BLOCKHASH(number - distance) and BLOBHASH(0) separately.
            let mut code = vec![0x63];
            code.extend((BLOCK_NUMBER - distance).to_be_bytes());
            code.extend([0x40, 0x5f, 0x55, 0x5f, 0x49, 0x60, 1, 0x55, 0]);
            state.install(STORE, &code);
        }
        if matches!(case, Case::Messages | Case::Authorization) {
            state.install(LOGGER, &[0x5f, 0x5f, 0xa0, 0]);
            state.install(REVERTER, &[0x5f, 0x5f, 0xa0, 0x5f, 0x5f, 0xfd]);
        }
        state.fund(sender);
        if case == Case::RangeGas {
            // Cover the maximum fee reservation for the 2^26 byte copy.
            state.world.get_mut(&sender).unwrap().balance = U256::from(200_000_000u64);
        }
    }
    let Prestate {
        world: mut before,
        codes,
    } = state;
    if case == Case::StorageReset {
        // Both destinations have no code and zero nonce. Supply only the old
        // storage root. Init must not need the preimages for either slot.
        let storage_root = storage_root_unhashed([
            (B256::ZERO, U256::from(340)),
            (B256::from(U256::from(1)), U256::from(19)),
        ]);
        for nonce in [5, 6] {
            before.insert(
                sender.create(nonce),
                TrieAccount {
                    balance: U256::from(37),
                    storage_root,
                    ..Default::default()
                },
            );
        }
    }
    let mut after = before.clone();
    let mut transactions = vec![];
    let mut receipts = vec![];
    let mut bloom = [0; 256];
    let mut used = 0u64;
    let mut blob_gas = 0u64;
    let mut withdrawals = vec![];
    if case != Case::Empty {
        if case != Case::FaultThenCall {
            after.get_mut(&BEACON).unwrap().storage_root =
                storage_root_unhashed([(B256::ZERO, U256::from_be_bytes(BEACON_ROOT))]);
        }
        let calls = if case == Case::FaultThenCall {
            vec![(Some(REVERTER), 100_000), (Some(LOGGER), 21_379)]
        } else if !exact_gas.is_empty() {
            exact_gas
                .iter()
                .copied()
                .map(|(to, gas, _)| (Some(to), 21_000 + gas))
                .collect()
        } else if case == Case::InstructionFetch {
            after.get_mut(&STORE).unwrap().storage_root = storage_root_unhashed([
                (B256::ZERO, U256::from_limbs(number(&FETCH_CODE[17..49]))),
                (
                    B256::from(U256::from(1)),
                    U256::from_limbs(number(&FETCH_CODE[..32])),
                ),
            ]);
            let branches = (3 + 8 + 1) + (2 + 3 + 3 + 3 + 10);
            let push_store = 3 + 2 + 22_100;
            let copy = 3 + 3 + 2 + 3 + 3 + 3; // includes one word of memory growth
            let load_store = 2 + 3 + 3 + 22_100;
            let gas = 21_000 + branches + push_store + copy + load_store + 3;
            vec![
                (Some(STORE), gas),
                (Some(REVERTER), 100_000),
                (Some(HIGH_JUMP), 100_000),
                (Some(PAST_END), 100_000),
            ]
        } else if case == Case::NestedRevert {
            after.get_mut(&STORE).unwrap().storage_root =
                storage_root_unhashed([(B256::ZERO, U256::from(1))]);
            // Cold set, one memory word, then warm self-CALL expanding to two.
            let parent = 18 + (5 + 22_100) + 11 + (17 + 100 + 3);
            // Warm dirty write and warm read. The child returns unused gas.
            let child = 18 + 1 + (5 + 100) + (2 + 100 + 8) + 5;
            let checks = (2 + 100 + 9) + 14 + 15 + 13;
            vec![
                (Some(STORE), 21_000 + parent + child + checks),
                (Some(LOGGER), 21_379),
            ]
        } else if case == Case::PushStackLimit {
            vec![(Some(REVERTER), 100_000)]
        } else if case == Case::Deployment {
            // The only STOP preimage is created by the first transaction.
            vec![(None, 53_274), (Some(sender.create(5)), 21_000)]
        } else if case == Case::StorageReset {
            // Two ten-byte init programs with a cold load, warm set and
            // empty RETURN or REVERT. Both use the fresh zero original.
            let gas = 53_000 + 160 + 2 + 2_100 + 20_000 + 14;
            vec![(None, gas), (None, gas)]
        } else if let Case::Environment(distance) = case {
            // An out-of-range lookup stores zero into an already zero slot.
            let store = if (1..=256).contains(&distance) {
                22_100
            } else {
                2_200
            };
            let used = 21_000 + 3 + 20 + 2 + store + 2 + 3 + 3 + 22_100;
            vec![
                (Some(STORE), used),
                (Some(Address::repeat_byte(0x99)), 21_000),
            ]
        } else if case == Case::Authorization {
            // Authorize the sender itself. Its designation must be readable
            // at admission of the very next envelope, despite the revert.
            let before_refund = 21_383 + 25_000;
            vec![
                (Some(REVERTER), before_refund - before_refund / 5),
                (Some(LOGGER), 21_379),
            ]
        } else {
            vec![
                (Some(LOGGER), 21_379),
                (Some(REVERTER), 21_383),
                (Some(LOGGER), 21_379),
            ]
        };
        for (i, (to, gas)) in calls.into_iter().enumerate() {
            let nonce = after[&sender].nonce;
            let success = if !exact_gas.is_empty() {
                exact_gas[i].2
            } else if case == Case::InstructionFetch {
                to == Some(STORE)
            } else {
                to != Some(REVERTER) && !(case == Case::StorageReset && i == 1)
            };
            let data: &[u8] = if case == Case::DataWindows {
                &payload
            } else if case == Case::StorageReset {
                // SSTORE(0, SLOAD(0) + 1), then commit the first and revert the second.
                let exit = if success { 0xf3 } else { 0xfd };
                &[0x5f, 0x54, 0x60, 1, 1, 0x5f, 0x55, 0x5f, 0x5f, exit]
            } else if to.is_some() {
                &[]
            } else {
                &[0x60, 1, 0x5f, 0xf3]
            };
            let kind = if matches!(case, Case::Environment(_)) {
                [3, 0][i]
            } else if i == 0 && case == Case::Authorization {
                4
            } else {
                2
            };
            let limit = if !exact_gas.is_empty() { gas } else { 100_000 };
            transactions.push(signed(&key, nonce, to, data, kind, limit));
            used += gas;
            let from = after.get_mut(&sender).unwrap();
            from.nonce += 1;
            if kind == 3 {
                blob_gas += 1 << 17;
                from.balance -= U256::from(1u64 << 17);
            }
            if kind == 4 {
                from.nonce += 1;
                from.code_hash = keccak256([&[0xef, 1, 0][..], LOGGER.as_slice()].concat());
            }
            from.balance -= U256::from(5 * gas + 7 * u64::from(success));
            after.entry(MINER).or_default().balance += U256::from(3 * gas);
            if success {
                let address = to.unwrap_or_else(|| sender.create(nonce));
                let dest = after.entry(address).or_default();
                dest.balance += U256::from(7u64);
                if to.is_none() {
                    dest.nonce = 1;
                    if case == Case::StorageReset {
                        dest.storage_root = storage_root_unhashed([(B256::ZERO, U256::from(1))]);
                    } else {
                        dest.code_hash = keccak256([0]);
                    }
                }
            }
            let mut bits = [0u8; 256];
            let mut logs = vec![];
            if to == Some(LOGGER) {
                for &pair in keccak256(LOGGER)[..6].as_chunks::<2>().0 {
                    let bit = u16::from_be_bytes(pair) as usize & 2047;
                    bits[255 - bit / 8] |= 1 << (bit % 8);
                }
                bloom = bits;
                logs.push(list(&[
                    encode(LOGGER.as_slice()),
                    list(&[]),
                    encode(&[][..]),
                ]));
            }
            receipts.push(typed(
                kind,
                &[
                    encode(success as u64),
                    encode(used),
                    encode(bits.as_slice()),
                    list(&logs),
                ],
            ));
        }
        for (i, amount) in [7u64, 17].into_iter().enumerate() {
            withdrawals.push(list(&[
                encode(10 + i),
                encode(356 + i),
                encode(sender.as_slice()),
                encode(amount),
            ]));
            after.get_mut(&sender).unwrap().balance += U256::from(amount * 1_000_000_000);
        }
    }
    let mut parent = Header::parent(&before);
    let mut headers = Vec::new();
    if let Case::Environment(distance @ 2..=256) = case {
        let mut ancestor = Header::parent(&before);
        for i in (2..=distance).rev() {
            ancestor.number = u64::from(BLOCK_NUMBER - i);
            ancestor.time = TIME - 12 * u64::from(i);
            let raw = ancestor.encode();
            ancestor.parent = keccak256(&raw);
            headers.push(raw);
        }
        parent.parent = ancestor.parent;
    }
    headers.push(parent.encode());
    if let Case::Environment(distance) = case {
        let mut slots = vec![(
            B256::from(U256::from(1)),
            U256::from_be_bytes(VERSIONED_HASH),
        )];
        if (1..=256).contains(&distance) {
            let oldest = keccak256(&headers[0]);
            slots.push((B256::ZERO, U256::from_be_bytes(oldest.0)));
        }
        after.get_mut(&STORE).unwrap().storage_root = storage_root_unhashed(slots);
    }
    let mut child = Header {
        blob_gas,
        bloom,
        withdrawals: ordered_trie_root_encoded(&withdrawals),
        ..parent.child(&after, &transactions, &receipts, used)
    };
    match alter {
        Alter::None => {}
        // Leave the queried hash and both public headers unchanged.
        Alter::History => headers.swap(127, 128),
        Alter::Transactions => child.transactions[0] ^= 1,
        Alter::Receipts => child.receipts[0] ^= 1,
        Alter::Gas => child.used += 1,
        Alter::BlobGas => child.blob_gas += 1 << 17,
        Alter::State => child.state[0] ^= 1,
        Alter::Bloom => child.bloom[0] ^= 1,
        Alter::Requests => child.requests[0] ^= 1,
        Alter::Withdrawals => child.withdrawals[0] ^= 1,
    }
    let raw = child.block(&transactions, &withdrawals);
    let mut state = nodes(&before);
    if matches!(case, Case::Unaffordable(_)) {
        // Withhold the account's leaf, as in a witness recorded by Reth.
        let account = encode(&before[&UNREAD]);
        let all = state.len();
        state.retain(|node| !node.windows(account.len()).any(|bytes| bytes == account));
        assert_eq!(state.len() + 1, all);
    }
    let witness = ExecutionWitness {
        headers,
        state,
        codes: codes.into_values().collect(),
    };
    Input::from_rlp(&raw, witness).unwrap()
}

fn execute(p: &BuiltProgram, case: Case, alter: Alter) {
    let input = fixture(case, alter);
    let public = block::statement(
        keccak256(input.witness.headers.last().unwrap()).0,
        keccak256(&input.header).0,
    );
    let (mut state, args) = input.seed().unwrap();
    let (rows, []) = witness::wg1(&mut state, &args);
    if case == Case::InstructionFetch {
        // No later opcode can consume the truncated immediate. Check the
        // final depth-zero stack word when the transaction closes instead.
        let close = witness::component_index(witness::id!(evm::workers::close_scratch));
        assert!(rows.iter().any(|r| {
            r.component == close && matches!(r.inputs(), [_, _, 0, _, 0x5b00, 0, 0, 0])
        }));
    }
    if case == Case::PushStackLimit {
        // A premature fault would give the same receipt. Require the last
        // legal PUSH to have written its marker at the top of the stack.
        let close = witness::component_index(witness::id!(evm::workers::close_scratch));
        assert!(rows.iter().any(|r| {
            r.component == close && matches!(r.inputs(), [_, _, 1023, _, 42, 0, 0, 0])
        }));
    }
    let w = checks::write(&rows, 2);
    assert_eq!(
        checks::balanced(p, &w, vec![public], vec![]),
        alter == Alter::None,
        "{case:?} {alter:?}"
    );
}

#[test]
fn signer_memo_matches_only_the_complete_recovery_call() {
    use evm::{
        Coordinator,
        transaction::{buffer, envelope},
    };
    use witness::CallMemo;

    fn decode(
        bytes: &[u8],
        tx: u64,
        step: u64,
        memo: Option<&mut CallMemo>,
    ) -> (Vec<witness::Instance>, [u64; 39]) {
        let mut state = Coordinator::default();
        let image = u64::from(state.supply_input(bytes.to_vec()));
        let len = bytes.len() as u64;
        let time = tx << 40;
        let open = [image, 0, len, 0, time | 2];
        let (_, []) = witness::wg1_at(&mut state, witness::id!(buffer::word), &open);
        let args = [image, len, 1, time | step, step];
        let target = witness::id!(envelope::decode);
        let mut rows = Vec::new();
        let out = match memo {
            Some(memo) => witness::wg0_at_into(&mut state, target, &args, &mut rows, memo),
            None => witness::wg1_at_into(&mut state, target, &args, &mut rows),
        };
        (rows, out)
    }

    checks::generated(|| {
        let input = fixture(Case::Messages, Alter::None);
        let raw = &input.transactions[0];
        let expected = decode(raw, 4, 3, None);
        let mut memo = CallMemo::new(witness::id!(evm::precompile::signature::recover));
        assert_eq!(decode(raw, 4, 3, Some(&mut memo)), expected);
        let key: [u64; 15] = memo.inputs().unwrap().try_into().unwrap();
        assert_eq!(memo.lookup(&key).unwrap().len(), 5);
        for i in 0..key.len() {
            let mut other = key;
            other[i] ^= 1;
            assert!(memo.lookup(&other).is_none(), "argument word {i}");
        }
        assert!(memo.lookup(&key[..14]).is_none());

        // Actual hits omit the recovery subtree and preserve every return
        // word, including the variable end step. Misses run the full subtree.
        let (rows, answer) = decode(raw, 4, 3, Some(&mut memo));
        assert!(rows.len() < expected.0.len());
        assert_eq!(answer, expected.1);
        for (bytes, tx, step) in [(raw, 5, 3), (raw, 4, 4), (&input.transactions[1], 4, 3)] {
            assert_eq!(
                decode(bytes, tx, step, Some(&mut memo)),
                decode(bytes, tx, step, None)
            );
        }
        assert_eq!(memo.inputs(), Some(key.as_slice()));
        assert_eq!(decode(raw, 4, 3, None), expected);
    });
}

#[test]
fn repeated_push_faults_only_after_filling_the_stack() {
    checks::generated(|| execute(&checks::build(), Case::PushStackLimit, Alter::None));
}

#[test]
fn instruction_fetch_uses_original_byte_offsets() {
    checks::generated(|| execute(&checks::build(), Case::InstructionFetch, Alter::None));
}

#[test]
fn repeated_push_and_taken_jump_charge_exact_gas() {
    checks::generated(|| execute(&checks::build(), Case::InstructionGas, Alter::None));
}

#[test]
fn word_accesses_charge_only_for_growth_and_reject_oversized_offsets() {
    checks::generated(|| execute(&checks::build(), Case::MemoryGas, Alter::None));
}

#[test]
fn memory_ranges_charge_the_farthest_nonempty_end_once() {
    checks::generated(|| execute(&checks::build(), Case::RangeGas, Alter::None));
}

#[test]
fn input_and_return_windows_preserve_only_their_own_bytes() {
    checks::generated(|| execute(&checks::build(), Case::DataWindows, Alter::None));
}

#[test]
fn unaffordable_call_does_not_read_the_target() {
    checks::generated(|| {
        execute(
            &checks::build(),
            Case::Unaffordable(Access::Call),
            Alter::None,
        )
    });
}

#[test]
fn unaffordable_callcode_does_not_read_the_target() {
    checks::generated(|| {
        execute(
            &checks::build(),
            Case::Unaffordable(Access::CallCode),
            Alter::None,
        )
    });
}

#[test]
fn unaffordable_call_does_not_read_the_delegate() {
    checks::generated(|| {
        execute(
            &checks::build(),
            Case::Unaffordable(Access::Delegation),
            Alter::None,
        )
    });
}

#[test]
fn unaffordable_selfdestruct_does_not_read_the_beneficiary() {
    checks::generated(|| {
        execute(
            &checks::build(),
            Case::Unaffordable(Access::SelfDestruct),
            Alter::None,
        )
    });
}

#[test]
fn transaction_workers_match_serial_discovery() {
    assert!(evm_block::execute(fixture(Case::Messages, Alter::None), 0).is_err());
    checks::generated(|| {
        for case in [
            Case::Empty,
            Case::FaultThenCall,
            Case::NestedRevert,
            Case::InstructionFetch,
            Case::InstructionGas,
            Case::MemoryGas,
            Case::RangeGas,
            Case::DataWindows,
            Case::Messages,
            Case::StorageReset,
            Case::Deployment,
            Case::Authorization,
            Case::Environment(256),
            Case::Requests,
            Case::BlobLimit,
            Case::Mainnet,
        ] {
            let input = fixture(case, Alter::None);
            if !matches!(case, Case::Empty | Case::Mainnet) {
                assert!(input.transactions.len() >= 2);
            }
            let (mut state, args) = input.seed().unwrap();
            let (rows, []) = witness::wg1(&mut state, &args);
            let serial = checks::write(&rows, 1);
            for workers in [2, 4] {
                let input = fixture(case, Alter::None);
                let parallel = evm_block::execute(input, workers).unwrap();
                assert!(
                    serial.components == parallel.components,
                    "{case:?} component layout"
                );
                assert!(
                    serial.images == parallel.images,
                    "{case:?} WG2 images with {workers} workers"
                );
            }
        }
    });
}

#[test]
fn stateless_execution() {
    checks::generated(|| {
        let p = checks::build();
        for case in [
            Case::Empty,
            Case::FaultThenCall,
            Case::NestedRevert,
            Case::Messages,
            Case::Deployment,
            Case::StorageReset,
            Case::System,
            Case::Requests,
            Case::Mainnet,
            Case::BlobLimit,
            Case::Authorization,
            Case::Environment(1),
            Case::Environment(2),
            Case::Environment(256),
            Case::Environment(257),
        ] {
            execute(&p, case, Alter::None);
        }
    });
}

#[test]
fn header_must_commit_to_execution() {
    checks::generated(|| {
        let p = checks::build();
        execute(&p, Case::Environment(256), Alter::History);
        for alter in [
            Alter::Transactions,
            Alter::Receipts,
            Alter::Gas,
            Alter::BlobGas,
            Alter::State,
            Alter::Bloom,
            Alter::Requests,
            Alter::Withdrawals,
        ] {
            execute(&p, Case::Messages, alter);
        }
    });
}

#[cfg(feature = "proof")]
#[test]
fn proof_binds_both_headers() {
    checks::generated(|| {
        let key = evm_block::Key::new().unwrap();
        let mut workspace = rcs::ProverWorkspace::default();
        let mut cache = evm_block::ImageCache::new(0);
        #[cfg(feature = "timings")]
        {
            let stats = serde_json::to_value(key.program_stats().unwrap()).unwrap();
            let components = stats["components"].as_array().unwrap();
            let sum = |field: &str| {
                components
                    .iter()
                    .map(|c| c[field].as_u64().unwrap())
                    .sum::<u64>()
            };
            for field in [
                "witness_bits",
                "io_bits",
                "boolean_targets",
                "field_targets",
            ] {
                assert_eq!(stats["total"][field], sum(field));
            }
            let unique = stats["total"]["vspark_ops"].as_u64().unwrap();
            assert!(unique > 0 && unique <= sum("vspark_ops"));
            let dictionary = stats["vspark_dictionary_bytes"].as_u64().unwrap();
            assert!(dictionary > 0);
            assert!(stats["vspark_bytes"].as_u64().unwrap() > dictionary);
            assert!(stats["vspark_depth"].as_u64().unwrap() > 0);
            let linear = &stats["linear_layer"];
            assert_eq!(
                linear["component_bits"],
                components.len().next_power_of_two().ilog2()
            );
            for field in ["support_rows", "support_columns", "nonzeros"] {
                assert!(linear[field].as_u64().unwrap() > 0);
            }
            for opening in ["point", "fresh"] {
                assert!(linear[opening]["products"].as_u64().unwrap() > 0);
                assert!(linear[opening]["sum_terms"].as_u64().unwrap() > 0);
            }
            let widths = stats["tuple_bits"].as_array().unwrap();
            assert_eq!(widths.len(), components.len());
            for (i, entry) in widths.iter().enumerate() {
                let [send, receive]: [Vec<usize>; 2] =
                    serde_json::from_value(entry.clone()).unwrap();
                let layout = &stats["layout"][i];
                assert_eq!(layout["slots"][0], send.len());
                assert_eq!(layout["slots"][1], receive.len());
                if layout["keccak"] == true {
                    assert_eq!(receive, [3328]);
                } else if layout["mul256"] == true {
                    assert_eq!(receive, [1152]);
                } else {
                    assert_eq!([send.as_slice(), receive.as_slice()], writer::TUPLE_BITS[i]);
                }
            }
        }
        for case in [
            Case::Messages,
            Case::FaultThenCall,
            Case::NestedRevert,
            Case::MemoryGas,
            Case::RangeGas,
            Case::DataWindows,
            Case::Mainnet,
            Case::BlobLimit,
            Case::Environment(256),
            Case::StorageReset,
        ] {
            let input = fixture(case, Alter::None);
            let mut parent = keccak256(input.witness.headers.last().unwrap()).0;
            let mut child = keccak256(&input.header).0;
            // Require the same complete proof across serial discovery, transaction
            // replay, and reuse of the prover workspace.
            let block = key.prove(parent, child, input, 1).unwrap();
            let wire = serde_json::to_vec(&block).unwrap();
            let reused = key
                .prove_with_buffers(
                    parent,
                    child,
                    fixture(case, Alter::None),
                    2,
                    Some(&mut workspace),
                    Some(&mut cache),
                )
                .unwrap();
            if case == Case::Messages {
                assert_eq!(cache.retained_bytes(), 0);
                cache = evm_block::ImageCache::new(usize::MAX);
            } else {
                assert!(cache.retained_bytes() > size_of::<writer::Witness>());
            }
            assert!(wire == serde_json::to_vec(&reused).unwrap());
            let mut proof: evm_block::BlockProof = serde_json::from_slice(&wire).unwrap();
            key.verify(parent, child, &proof).unwrap();
            parent[0] ^= 1;
            assert!(key.verify(parent, child, &proof).is_err());
            parent[0] ^= 1;
            child[31] ^= 1;
            assert!(key.verify(parent, child, &proof).is_err());
            child[31] ^= 1;
            proof.proof[0] ^= 1;
            assert!(key.verify(parent, child, &proof).is_err());
            proof.proof[0] ^= 1;
            proof.counts.fill(0);
            assert!(key.verify(parent, child, &proof).is_err());
        }
        assert!(workspace.scratch_bytes() > 0);

        // Invalid inputs before seeding preserve the last verified witness.
        let held = cache.retained_bytes();
        let mut invalid = fixture(Case::Messages, Alter::None);
        invalid.witness.headers.clear();
        assert!(
            key.prove_with_buffers([0; 32], [0; 32], invalid, 2, None, Some(&mut cache))
                .is_err()
        );
        assert_eq!(cache.retained_bytes(), held);

        // A malformed header passes the seed check, then fails discovery.
        let mut malformed = fixture(Case::Messages, Alter::None);
        malformed.header.clear();
        assert!(
            key.prove_with_buffers([0; 32], [0; 32], malformed, 2, None, Some(&mut cache))
                .is_err()
        );
        assert_eq!(cache.retained_bytes(), 0);
    });
}

fn recorded(raw: &[u8], json: &[u8], parent: B256, child: B256) -> Input {
    let mut witness = evm_block::decode_witness(json).unwrap();
    witness.codes.reverse();
    witness.state.reverse();
    let input = Input::from_rlp(raw, witness).unwrap();
    assert_eq!(keccak256(input.witness.headers.last().unwrap()), parent);
    assert_eq!(keccak256(&input.header), child);
    input
}

// Ethereum mainnet 26,709,514. One legacy transfer and 16 withdrawals.
// The opening includes just the parent, four system contracts and the
// union of the pre-state paths for seven accounts and eleven storage keys.
fn mainnet_fixture() -> Input {
    recorded(
        include_bytes!("data/26709514.rlp"),
        include_bytes!("data/26709514.json"),
        alloy_primitives::b256!("14b2a08dbe0bb58a485df8214987f17509aa41d5ac1bfa26bbb1e2ca565587ca"),
        alloy_primitives::b256!("86adbd05a6b25c34f47d07b0c7712b4c7d89a01da0f019fd02505ae700a9fc4f"),
    )
}

// Constructed with execution-specs BPO2 at a7c0f8f66608c9c4d0f0a77a03abfdb3754adb58.
// At the activation timestamp, four signed type 3 envelopes use 6+6+6+3
// blobs. The reserve rule raises excess from 24,000,000 to 24,305,834.
fn blob_limit_fixture() -> Input {
    recorded(
        include_bytes!("data/blob-limit.rlp"),
        include_bytes!("data/blob-limit.json"),
        alloy_primitives::b256!("d56006843b38dbd93a531678caf388e7cfc3ac781fb97e17ff6ac79c3ec26ac3"),
        alloy_primitives::b256!("c77ab212cf7fd454ef84a6d5db351fec0d745f4037becd04585f29285838b907"),
    )
}

// Ethereum execution-specs Osaka at a7c0f8f66608c9c4d0f0a77a03abfdb3754adb58
// computed the commitments. Three signed type 1 calls enqueue a withdrawal,
// enqueue a consolidation, and emit a synthetic deposit event. The withdrawal
// call also includes a storage access list. No post-state nodes are supplied.
fn request_fixture() -> Input {
    recorded(
        include_bytes!("data/requests.rlp"),
        include_bytes!("data/requests.json"),
        alloy_primitives::b256!("66addafd2a96c824dee60b8077b57846097c8a308097527ce06981e8366b0209"),
        alloy_primitives::b256!("3695648739c4d3b10d37c5237cafcae2383758ece566939c85800f60814d8295"),
    )
}

#[test]
fn reject_malformed_block_inputs() {
    let load = || evm_block::decode_witness(include_bytes!("data/requests.json")).unwrap();
    let raw = include_bytes!("data/requests.rlp");
    let mut extra = raw.to_vec();
    extra.push(0x80);
    assert!(Input::from_rlp(&extra, load()).is_err());
    let mut input = Input::from_rlp(raw, load()).unwrap();
    input.witness.headers.clear();
    assert!(input.seed().is_err());
    let mut input = request_fixture();
    input.witness.headers = vec![input.witness.headers.pop().unwrap(); 257];
    assert!(input.seed().is_err());
    let input = request_fixture();
    let empty = list(&[]);
    let uncles = list(&[
        input.header.clone(),
        empty.clone(),
        list(&[input.header]),
        empty,
    ]);
    assert!(Input::from_rlp(&uncles, load()).is_err());
    assert!(evm_block::decode_witness(br#"{"codes":["0xgg"],"headers":[],"state":[]}"#).is_err());
}

/// Run the standard predeploys, with a nonempty history ring and withdrawal
/// excess. The parent hash overwrites one slot, and the excess is cleared.
fn system_fixture() -> Input {
    use alloy_eips::{
        eip2935::HISTORY_STORAGE_CODE, eip4788::BEACON_ROOTS_CODE,
        eip7002::WITHDRAWAL_REQUEST_PREDEPLOY_CODE, eip7251::CONSOLIDATION_REQUEST_PREDEPLOY_CODE,
    };
    let mut before = World::new();
    let mut codes = vec![];
    for (address, code) in [
        (BEACON, &BEACON_ROOTS_CODE),
        (HISTORY, &HISTORY_STORAGE_CODE),
        (WITHDRAW, &WITHDRAWAL_REQUEST_PREDEPLOY_CODE),
        (CONSOLIDATE, &CONSOLIDATION_REQUEST_PREDEPLOY_CODE),
    ] {
        codes.push(code.to_vec());
        before.insert(
            address,
            TrieAccount {
                nonce: 1,
                code_hash: keccak256(code),
                ..Default::default()
            },
        );
    }
    let slot = |index: u64| B256::from(U256::from(index));
    let index = 23_000_000 % 8191;
    let mut state = Vec::new();
    for (address, key, value) in [(HISTORY, index, 1337u64), (WITHDRAW, 0, 2)] {
        let hash = storage_root_unhashed([(slot(key), U256::from(value))]);
        before.get_mut(&address).unwrap().storage_root = hash;
        state.extend(openings(
            vec![(keccak256(slot(key)), encode(value))],
            number(hash.as_slice()),
        ));
    }
    state.extend(nodes(&before));
    let parent = Header::parent(&before);
    let hash = keccak256(parent.encode());
    let mut after = before;
    let timestamp = TIME % 8191;
    after.get_mut(&BEACON).unwrap().storage_root = storage_root_unhashed([
        (slot(timestamp), U256::from(TIME)),
        (slot(timestamp + 8191), U256::from_be_bytes(BEACON_ROOT)),
    ]);
    after.get_mut(&HISTORY).unwrap().storage_root =
        storage_root_unhashed([(slot(index), U256::from_be_bytes(hash.0))]);
    after.get_mut(&WITHDRAW).unwrap().storage_root = EMPTY_ROOT_HASH;
    let child = Header {
        parent: hash,
        number: parent.number + 1,
        time: TIME,
        used: 0,
        ..Header::parent(&after)
    };
    let raw = list(&[child.encode(), list(&[]), list(&[]), list(&[])]);
    Input::from_rlp(
        &raw,
        ExecutionWitness {
            headers: vec![parent.encode()],
            codes,
            state,
        },
    )
    .unwrap()
}
