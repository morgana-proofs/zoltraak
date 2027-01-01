//! The account leaf binds four 256-bit histories. Image handles are local
//! to execution, never stored as account fields.
use crate::{Context, Kv, Table, Wire, bytes::is_zero, channels::*, opcodes::gas, storage::Local};
use rcs::dsl::build::{Builder, Config, Dag, helpers::*, primitives::*};

/// Keccak-256 of an empty byte string in stack limb order.
pub const EMPTY_CODE_HASH: crate::Word = [
    0x7bfad8045d85a470,
    0xe500b653ca82273b,
    0x927e7db2dcc703c0,
    0xc5d2460186f7233c,
];

pub fn empty_code_hash(b: &mut Builder<impl Config>) -> Wire {
    b.constant(256, &EMPTY_CODE_HASH)
}

pub(crate) fn same(b: &mut Builder<impl Config>, x: Wire, y: Wire) -> Wire {
    let diff = b.apply(xor, (x, y));
    is_zero(b, diff)
}

pub(crate) fn narrow(b: &mut Builder<impl Config>, word: Wire, n: usize) -> Wire {
    let (x, high) = b.apply(split, (word, n));
    let clear = zero(b, high.bits());
    equal(b, high, clear);
    x
}

#[derive(Clone, Copy)]
pub struct Account {
    pub address: Wire,
    pub present: Wire,
    pub nonce: Wire,
    pub balance: Wire,
    pub code_hash: Wire,
}

fn empty_code(b: &mut Builder<impl Config>, present: Wire, hash: Wire) -> Wire {
    let empty = empty_code_hash(b);
    let no_code = same(b, hash, empty);
    let has_code = b.apply(not, no_code);
    let live = b.and(present, has_code);
    b.apply(not, live)
}

impl Account {
    pub fn empty_code(self, b: &mut Builder<impl Config>) -> Wire {
        empty_code(b, self.present, self.code_hash)
    }

    pub fn deployable(self, b: &mut Builder<impl Config>) -> Wire {
        let empty = self.empty_code(b);
        let unused = is_zero(b, self.nonce);
        b.and(empty, unused)
    }

    pub fn dead(self, b: &mut Builder<impl Config>) -> Wire {
        let empty = self.deployable(b);
        let no_funds = is_zero(b, self.balance);
        b.and(empty, no_funds)
    }
}

impl<C: Config> Context<'_, '_, C> {
    /// EXTCODESIZE and EXTCODECOPY need only presence and the stored digest.
    pub(crate) fn stored_code(&mut self, address: Wire) -> (Wire, Wire) {
        let present = self.field(address, 0);
        let present = narrow(self.b, present, 1);
        let hash = self.field(address, 3);
        (hash, empty_code(self.b, present, hash))
    }

    pub(crate) fn field(&mut self, address: Wire, i: u64) -> Wire {
        let key = self.b.constant(256, &[i, 0, 0, 0]);
        self.get(Table::Account.at(address, key))
    }

    pub(crate) fn update(&mut self, address: Wire, i: u64, value: Wire) {
        let bits = match i {
            0 => 1,
            1 => 64,
            2 | 3 => 256,
            4 => 24,
            _ => unreachable!(),
        };
        let word = self.b.apply(zero_ext_high, (width(value, bits), 256));
        let key = self.b.constant(256, &[i, 0, 0, 0]);
        self.set(Table::Account.at(address, key), word);
    }

    pub fn account(&mut self, address: Wire) -> Account {
        let present = self.field(address, 0);
        let nonce = self.field(address, 1);
        Account {
            address,
            present: narrow(self.b, present, 1),
            nonce: narrow(self.b, nonce, 64),
            balance: self.field(address, 2),
            code_hash: self.field(address, 3),
        }
    }

    /// Credit the current balance, materializing an absent account only
    /// for a nonzero payment. Consecutive payments may alias.
    pub fn credit(&mut self, address: Wire, amount: Wire) {
        let empty = is_zero(self.b, width(amount, 256));
        if self.b.branch(empty) {
            return;
        }
        let to = self.account(address);
        self.credit_balance(to, amount);
    }

    fn credit_balance(&mut self, to: Account, amount: Wire) {
        let total = checked_add(self.b, to.balance, amount);
        self.update(to.address, 2, total);
        let present = self.b.constant(1, &[1]);
        self.update(to.address, 0, present);
        let empty = empty_code_hash(self.b);
        let hash = select(self.b, to.present, to.code_hash, empty);
        self.update(to.address, 3, hash);
    }

    /// Transfer a nonzero balance between distinct addresses. For CALL,
    /// suspend the parent first so a child failure unwinds the transfer.
    pub fn transfer_call_value(&mut self, from: Wire, to: Account, value: Wire) {
        let b = &mut *self.b;
        let alias = same(b, from, to.address);
        let empty = is_zero(b, value);
        let clear = zero(b, 1);
        equal(b, alias, clear);
        equal(b, empty, clear);
        let balance = self.field(from, 2);
        let left = checked_sub(self.b, balance, value);
        self.update(from, 2, left);
        self.credit_balance(to, value);
    }

    /// Apply SELFDESTRUCT in a writable frame. The caller checks static
    /// mode and stack height, then exits immediately on either outcome.
    /// A false return means insufficient gas and requires a fault.
    #[must_use]
    pub fn selfdestruct(&mut self, beneficiary: Wire) -> bool {
        let writable = zero(self.b, 1);
        equal(self.b, self.hot().read_only(), writable);
        let owner = self.frame_account();
        // As in a CALL, pay for the access before reading the account.
        let warm = self.touch_account(beneficiary);
        let fee = gas::destruction(self.b, warm);
        if !self.try_charge(fee) {
            return false;
        }
        let balance = self.field(owner, 2);
        let to = self.account(beneficiary);
        let dead = to.dead(self.b);
        let empty = is_zero(self.b, balance);
        let pays = self.b.apply(not, empty);
        let fee = gas::new_account_cost(self.b, pays, dead);
        if !self.try_charge(fee) {
            return false;
        }
        let created = self.created_in_transaction(owner);
        let alias = same(self.b, owner, beneficiary);
        let distinct = self.b.apply(not, alias);
        let transfer = self.b.and(distinct, pays);
        if self.b.branch(transfer) {
            self.transfer_call_value(owner, to, balance);
        }
        if self.b.branch(created) {
            // Execution can still reach this account again before settlement.
            // In the self-beneficiary case only a new account burns its funds.
            let clear = zero(self.b, 256);
            if self.b.branch(alias) {
                self.update(owner, 2, clear);
            }
            let domain = Local::Deleted.domain(self.b, self.hot().transaction());
            let one = self.b.constant(256, &[1, 0, 0, 0]);
            self.write_key(domain, owner, clear, one);
        }
        true
    }
}
