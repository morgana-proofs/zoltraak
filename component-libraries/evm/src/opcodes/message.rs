//! CALL-family entry. Accesses and gas charges belong to the caller.
//! Value transfer is journaled only after the child checkpoint exists.
use super::*;
use crate::{
    FrameInfo, Precompile,
    account::{Account, same},
    bytes::is_zero,
};
use rcs::dsl::build::primitives::not;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Call,
    CallCode,
    Delegate,
    Static,
}

impl Kind {
    fn takes_value(self) -> bool {
        matches!(self, Self::Call | Self::CallCode)
    }

    pub fn child(
        self,
        b: &mut Builder<impl Config>,
        parent: FrameInfo,
        destination: Wire,
        amount: Wire,
    ) -> FrameInfo {
        if self == Self::Delegate {
            parent
        } else {
            self.direct_child(b, parent.account, parent.read_only, destination, amount)
        }
    }

    // Only DELEGATECALL carries the previous caller and value into the
    // child. The other three calls use just the current account.
    fn direct_child(
        self,
        b: &mut Builder<impl Config>,
        account: Wire,
        read_only: Wire,
        destination: Wire,
        amount: Wire,
    ) -> FrameInfo {
        debug_assert!(self != Self::Delegate);
        let is_static = self == Self::Static;
        FrameInfo {
            account: if self == Self::CallCode {
                account
            } else {
                destination
            },
            caller: account,
            value: if is_static { zero(b, 256) } else { amount },
            read_only: if is_static {
                b.constant(1, &[1])
            } else {
                read_only
            },
        }
    }
}

#[derive(Clone, Copy)]
pub enum Execution {
    Bytecode(Wire),
    Precompile(Wire),
    Empty,
}

impl<C: OpcodeRunner> Context<'_, '_, C> {
    /// Resolve a paid destination once. Return None only if the additional
    /// delegated access is unaffordable. The original account stays unchanged.
    pub fn resolve_call_code(&mut self, destination: Account) -> Option<Execution> {
        self.resolve_code(destination, true)
    }

    pub(crate) fn resolve_code(&mut self, destination: Account, charge: bool) -> Option<Execution> {
        let (direct, handler) = Precompile::dispatch(self.b, destination.address);
        if self.b.branch(direct) {
            return Some(Execution::Precompile(handler));
        }
        let empty = destination.empty_code(self.b);
        if self.b.branch(empty) {
            return Some(Execution::Empty);
        }
        let image = self.load_advised_code(destination.code_hash);
        let (is_delegated, target) = self.delegation(image.id);
        if !self.b.branch(is_delegated) {
            return Some(Execution::Bytecode(image.id));
        }
        if charge {
            if !self.charge_access(target) {
                return None;
            }
        } else {
            // A transaction warms the delegation target without a CALL charge.
            self.touch_account(target);
        }
        let (precompile, _) = Precompile::dispatch(self.b, target);
        if self.b.branch(precompile) {
            return Some(Execution::Empty);
        }
        let other = self.account(target);
        let empty = other.empty_code(self.b);
        if self.b.branch(empty) {
            return Some(Execution::Empty);
        }
        let image = self.load_advised_code(other.code_hash);
        Some(Execution::Bytecode(image.id))
    }
}

#[opcode]
pub fn call(ctx: Context) -> Handoff {
    invoke(ctx, Kind::Call)
}
#[opcode]
pub fn callcode(ctx: Context) -> Handoff {
    invoke(ctx, Kind::CallCode)
}
#[opcode]
pub fn delegatecall(ctx: Context) -> Handoff {
    invoke(ctx, Kind::Delegate)
}
#[opcode]
pub fn staticcall(ctx: Context) -> Handoff {
    invoke(ctx, Kind::Static)
}

fn invoke(mut ctx: Context<impl OpcodeRunner>, kind: Kind) -> Handoff {
    if ctx.stack_underflow(if kind.takes_value() { 7 } else { 6 }) {
        return ctx.exit(Outcome::Fault);
    }
    let [requested, address] = ctx.pop_at_dispatch();
    let address = ctx.b.apply(split, (address, 160)).0;
    let amount = if kind.takes_value() {
        ctx.pop_operand_at_dispatch()
    } else {
        zero(ctx.b, 256)
    };
    let [start, size, dst, len] = ctx.pop_at_dispatch();
    let empty = is_zero(ctx.b, amount);
    let pays = ctx.b.apply(not, empty);
    if kind == Kind::Call {
        let prohibited = ctx.b.and(ctx.hot().read_only(), pays);
        if ctx.b.branch(prohibited) {
            return ctx.exit(Outcome::Fault);
        }
    }
    let Some([input, output]) = ctx.try_call_ranges(start, size, dst, len) else {
        return ctx.exit(Outcome::Fault);
    };
    // Charge the transfer together with the access, before reading the
    // target. A stateless witness need not contain an account that the
    // caller cannot afford to load.
    let warm = ctx.touch_account(address);
    let mut fee = gas::access(ctx.b, warm);
    if kind.takes_value() {
        let transfer = gas::transfer_cost(ctx.b, pays);
        fee = checked_add(ctx.b, fee, transfer);
    }
    if !ctx.try_charge(fee) {
        return ctx.exit(Outcome::Fault);
    }
    let account = ctx.account(address);
    let Some(execution) = ctx.resolve_call_code(account) else {
        return ctx.exit(Outcome::Fault);
    };
    if kind == Kind::Call {
        let dead = account.dead(ctx.b);
        let cost = gas::new_account_cost(ctx.b, pays, dead);
        if !ctx.try_charge(cost) {
            return ctx.exit(Outcome::Fault);
        }
    }
    let budget = gas::forward(ctx.b, ctx.hot().gas(), requested, pays);
    // The operand and account reads have not touched this frame's
    // immutable fields since dispatch, so this step is fresh for them.
    let caller = kind.takes_value().then(|| ctx.account_at_current_step());
    let funds = if let Some(account) = caller {
        ctx.field(account, 2)
    } else {
        zero(ctx.b, 256)
    };
    let ok = gas::can_enter(ctx.b, ctx.hot().depth(), funds, amount);
    if !ctx.b.branch(ok) {
        ctx.charge(budget.debit);
        ctx.hot.gas = checked_add(ctx.b, ctx.hot.gas, budget.grant);
        ctx.call_without_child(false);
        return ctx.next();
    }

    let child = if kind == Kind::Delegate {
        ctx.info_at_current_step()
    } else {
        let caller = caller.unwrap_or_else(|| ctx.account_at_current_step());
        let read_only = ctx.hot().read_only();
        kind.direct_child(ctx.b, caller, read_only, address, amount)
    };
    let code = match execution {
        Execution::Bytecode(id) => id,
        _ => zero(ctx.b, 32),
    };
    ctx.enter_call(code, budget, child, input, output);
    if kind == Kind::Call {
        let alias = same(ctx.b, address, child.caller);
        let distinct = ctx.b.apply(not, alias);
        let transfer = ctx.b.and(distinct, pays);
        if ctx.b.branch(transfer) {
            ctx.transfer_call_value(child.caller, account, amount);
        }
    }
    match execution {
        Execution::Bytecode(_) => {
            let pc = ctx.hot().pc();
            ctx.next_at(pc)
        }
        Execution::Precompile(id) => ctx.handoff(id),
        Execution::Empty => ctx.exit(Outcome::Success),
    }
}
