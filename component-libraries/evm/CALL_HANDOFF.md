# Osaka CALL and CREATE

The [message handlers](src/opcodes/message.rs) implement CALL, CALLCODE,
DELEGATECALL and STATICCALL. The [creation handlers](src/opcodes/creation.rs)
implement CREATE and CREATE2. The [transaction engine](src/transaction/engine.rs)
also uses the account initialization and code deposit helpers for root
creation. The [block runner](src/block/runner.rs) owns settlement.

## What exists

- The [walker](../../docs/review/evm-state.md) authenticates block boundaries.
  In an opcode use [Kv](src/storage.rs) for current values and journaled
  writes. Wrap `Table::Account` fields 0–3 as presence, nonce, balance and
  stored code hash. Absent accounts have four zero fields. A present account
  with empty code has `keccak256([])` as its code hash. Check presence and
  nonce widths on every update. Keep image IDs out of these fields.
  Use presence to distinguish absence from the empty-code digest. An absent
  account needs no code load against its zero field.
- [Sealed images](CONTROLLER.md#code-loading-and-dispatch) support
  `ctx.load_advised_code(expected_hash)` and `ctx.load_memory_code(range)`.
  Bind execution to the current stored digest. A fresh verified load is fine.
  Images survive rollback. Account updates follow the journal.
- [Entry and return](src/calls.rs) already save PC + 1, bind calldata and
  the return window, rewind failed children, refund gas and push the result.
  Use the split entry methods when effects must run before the first fetch.
  The convenience methods `ctx.call` and `ctx.create` fetch immediately.
- The [stateless block input](../../docs/review/evm-block.md#prover-inputs)
  supplies raw pre-state nodes. The runner authenticates the merged paths
  and closes code images once per block. For a component test, seed a
  [structured opening](../../docs/review/evm-state.md#using-the-walker)
  before WG1 and close both resources explicitly.

## CALL entry

Use the [Osaka call rules](https://raw.githubusercontent.com/ethereum/execution-specs/master/src/ethereum/forks/osaka/vm/instructions/system.py).
Pop gas and address, then value for CALL and CALLCODE, then the input and
output offset/size pairs. Use the low 160 address bits.
Prove stack depth before any pop. Check both windows
with `try_memory_range` in the caller. A fault at this stage exits the caller.

| Instruction | Child account and storage | Child caller | CALLVALUE | Read only |
| --- | --- | --- | --- | --- |
| CALL | destination | current account | operand | inherited |
| CALLCODE | current account | current account | operand | inherited |
| DELEGATECALL | current account | inherited caller | inherited value | inherited |
| STATICCALL | destination | current account | zero | yes |

A [static](https://eips.ethereum.org/EIPS/eip-214) nonzero CALL faults.
CALLCODE checks balance and can carry value in static mode. Avoid self-transfer
writes. DELEGATECALL and STATICCALL never transfer funds.

1. Implement rollback-aware [account warmth](https://eips.ethereum.org/EIPS/eip-2929).
   The runner supplies the authenticated transaction seed, including active
   precompiles. Warmth lives in transaction-local state and can change in
   static frames. A child revert preserves the caller’s earlier touches.
   Charge 100 warm or 2600 cold. Check the exact 23-byte
   [delegation indicator](https://eips.ethereum.org/EIPS/eip-7702) in stored
   code. Follow at most one hop and charge the second access before capping
   gas. Preserve the original destination for the account rules in the table.
2. Quote [gas](https://raw.githubusercontent.com/ethereum/execution-specs/master/src/ethereum/forks/osaka/vm/gas.py)
   after expansion. Charge 9000 for value-bearing CALL or CALLCODE together
   with the access, before reading the target. Then charge 25000 for CALL
   with value to a dead account. For remaining gas `g`,
   `debit = min(requested_256, g - g / 64)`. Compare before narrowing.
   `grant = debit + stipend`, with 2300 stipend for those value-bearing calls
   and zero otherwise. Extend [suspend](src/frames.rs) to debit the caller
   and initialize the child separately. Keep equal amounts for other entries.
3. Prove both sides of depth and balance checks. Failure returns zero with
   empty returndata. Account for the failed attempt as `g - debit + grant`.
   [call_without_child](src/calls.rs) handles the flag and bytes only.
4. On entry establish the child checkpoint **before** transferring value.
   Use `ctx.enter_call` with the frame table above and the paid windows.
   Empty code succeeds after the required effects. For bytecode resume
   with `ctx.next_at(pc_zero)`. Reuse
   [finish_frame](src/calls.rs) on every child exit. Never advance twice.

## Precompile dispatch contract

Apply this route to direct message calls, including CALLCODE and DELEGATECALL
and eventually the transaction destination. CREATE and CREATE2 always
execute init code. A delegation indicator pointing at a precompile gives
empty code. Keep that case separate from a direct DELEGATECALL to a precompile.

Classify the **code address**, which can differ from `FrameInfo.account`.
Check all 160 bits against the [Osaka addresses](https://raw.githubusercontent.com/ethereum/execution-specs/master/src/ethereum/forks/osaka/vm/precompiled_contracts/__init__.py).
They are 0x01 through 0x11 plus 0x100. Check membership before the empty-code
shortcut. Use the same constrained comparisons for the route and the handler.

The default [OpcodeRunner](src/opcode.rs) resolves the handler in the active registry.
`Precompile` is a closed Rust enum with one variant per [Osaka handler](https://raw.githubusercontent.com/ethereum/execution-specs/master/src/ethereum/forks/osaka/vm/precompiled_contracts/mapping.py).
The [address map](src/precompile.rs) binds each variant to a distinct
continuation above 255 in `evm::EXECUTION`. A precompile address is
independent of its component ID.

Select among the runner's constant 64-bit IDs using the address comparisons.
Take one constrained precompile branch. No component ID comes from advice.
Use image ID zero in this child only as a no-fetch marker. After entry and
any value transfer, call `ctx.handoff(selected_id)`. The direct handler gets
the ordinary four hot lanes. Use `#[component(wtns_inputs = evm::HOT_WIDTHS)]`,
`Context::receive(b)` and `b.wtns_return([])`. Never dispatch by opcode byte.

Read `ctx.calldata()`. Charge the handler's gas once. Put the complete output
in fresh child RAM with a checked length, without billing EVM expansion for
this internal buffer. Use `ctx.precompile_output(length)` for that operation.
Pass its range to `C::exit` and let the saved CALL continuation copy the
prefix and preserve full returndata. A child fault returns no bytes and no gas.
The [preview tests](tests/osaka.rs) link the same handlers as the
[child-call tests](../../examples/evm_precompiles/tests/precompiles.rs).

## CREATE and CREATE2

1. Pop endowment, offset, size and, for CREATE2, salt. Fault in static mode.
   Charge 32000, memory expansion and [init code metering](https://eips.ethereum.org/EIPS/eip-3860)
   of 2 per rounded word. CREATE2 adds 6 per word. Reject lengths above
   49152 as a caller fault. Seal the exact paid range as the init image.
2. Derive the low 160 bits of Keccak over RLP of creator and **old** nonce
   for CREATE. For [CREATE2](https://eips.ethereum.org/EIPS/eip-1014) hash
   `0xff || creator_20 || salt_32 || init_image.digest_32` in network order.
3. Follow [creation order](https://raw.githubusercontent.com/ethereum/execution-specs/master/src/ethereum/forks/osaka/vm/instructions/system.py).
   Insufficient balance, exhausted nonce or depth returns zero with empty
   returndata, no increment and no forwarded gas consumed. Otherwise warm
   the destination and increment the creator nonce in the parent. A
   [collision](https://raw.githubusercontent.com/ethereum/execution-specs/master/src/ethereum/forks/osaka/state_tracker.py)
   consumes the forwarded gas and pushes zero. Check nonzero nonce or
   nonempty code. Existing balance alone permits creation. Clear the
   previous returndata on both early failure paths.
4. Enter with `ctx.enter_create`, forwarding `g - g / 64` and empty calldata.
   Inside the child journal, initialize the account with nonce one and the
   empty-code hash, preserve any prefunding, transfer the endowment and
   record creation in this transaction. Run the sealed init image at PC zero.
   A failed child rolls back these writes. The creator increment remains
   until a possible parent revert.
5. Implement the [deposit callback](src/calls.rs) before child retirement.
   Enforce the [Osaka runtime checks](https://raw.githubusercontent.com/ethereum/execution-specs/master/src/ethereum/forks/osaka/vm/interpreter.py)
   on the exact output, including empty output. Maximum 24576 bytes, no
   leading 0xef, 200 gas per byte. Seal the same slice and journal the code
   hash. The callback borrows the range, so provide a borrowing loader or
   rebuild a checked range for that same frame, offset and length. Failure
   faults creation. A real REVERT keeps its bytes.

**Storage reset.** A prefunded account with zero nonce and empty code can
have old storage. `initialize_created` journals a creation marker before
init. Reads in the new namespace start at zero, including the original
value used to price SSTORE. The [paired walk](../../docs/review/evm-state.md#creation-and-storage-reset)
binds the original root and a fresh tree that starts empty. A successful
creation replaces the whole old tree. A revert restores the marker and
old storage. The [block tests](../../examples/evm_block/tests/block.rs)
exercise both outcomes without supplying the old storage leaves.

## Review checks

- Exercise all four frame variants, a static CALL with value, static CALLCODE,
  a high gas limb, stipend accounting, depth and balance failure, aliased
  accounts and both directions of rollback. Use an unaligned short return
  window and check the uncopied suffix and full returndata.
- Check direct 0x04 and 0x100, ordinary 0x00, 0x12, 0x101 and a high address
  ending in 0x04. Compare direct DELEGATECALL with delegation to 0x04.
  Reject a forged target. Verify precompile output never pays a second
  memory expansion fee.
- Cover a prefunded address, nonce exhaustion, collision, empty init,
  init revert, failed deposit, successful deposit followed by parent
  revert, storage reset and a CREATE2 vector with a nonzero salt.
- Follow the [opcode checklist](OPCODES.md#handoff-checklist). Preview
  branching paths. Exercise straight-line helpers with generated witnesses,
  local constraints and permutation checks. Report each category separately.
