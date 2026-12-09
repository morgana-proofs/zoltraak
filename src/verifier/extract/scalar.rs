//! Field expressions are constants or references into one extraction. A field
//! with no equality/comparison operations prevents proof-driven Rust branches.
use super::Instruction;
use crate::{E, verifier::protocol::Scalar};
use std::{
    cell::RefCell,
    collections::HashMap,
    fmt,
    iter::Sum,
    ops::{Add, AddAssign, Mul, MulAssign},
};

#[derive(Default)]
struct Tape {
    instructions: Vec<Instruction>,
    registers: usize,
    literals: HashMap<E, usize>,
}

#[derive(Default)]
pub(super) struct Recorder(RefCell<Tape>);

#[derive(Clone, Copy)]
pub(super) enum Value<'a> {
    Constant(E),
    Register(&'a Recorder, usize),
}

impl fmt::Debug for Value<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Constant(e) => e.fmt(f),
            Self::Register(_, i) => write!(f, "r{i}"),
        }
    }
}

impl Recorder {
    fn emit(&self, op: Instruction, count: usize) -> usize {
        let mut tape = self.0.borrow_mut();
        let first = tape.registers;
        tape.registers += count;
        tape.instructions.push(op);
        first
    }
    pub(super) fn effect(&self, op: Instruction) {
        self.emit(op, 0);
    }
    pub(super) fn scalar(&self, op: Instruction) -> Value<'_> {
        Value::Register(self, self.emit(op, 1))
    }
    pub(super) fn vector(&self, op: Instruction, count: usize) -> Vec<Value<'_>> {
        let start = self.emit(op, count);
        (start..start + count)
            .map(|i| Value::Register(self, i))
            .collect()
    }
    pub(super) fn id(&self, value: Value<'_>) -> usize {
        match value {
            Value::Register(owner, id) => {
                assert!(std::ptr::eq(self, owner));
                id
            }
            Value::Constant(e) => {
                if let Some(&id) = self.0.borrow().literals.get(&e) {
                    return id;
                }
                let id = self.emit(Instruction::Literal(e.c0, e.c1), 1);
                self.0.borrow_mut().literals.insert(e, id);
                id
            }
        }
    }
    pub(super) fn ids(&self, values: &[Value<'_>]) -> Vec<usize> {
        values.iter().map(|&v| self.id(v)).collect()
    }
    pub(super) fn finish(self) -> Vec<Instruction> {
        self.0.into_inner().instructions
    }
}

impl<'a> Value<'a> {
    fn owner(&self) -> Option<&'a Recorder> {
        match self {
            Self::Register(r, _) => Some(r),
            Self::Constant(_) => None,
        }
    }
    /// Called only once all operands have been found to be public constants.
    fn constants(values: &[Self]) -> Vec<E> {
        values
            .iter()
            .map(|v| match v {
                Self::Constant(e) => *e,
                Self::Register(..) => unreachable!(),
            })
            .collect()
    }
}

impl Default for Value<'_> {
    fn default() -> Self {
        Self::ZERO
    }
}
impl Add for Value<'_> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Constant(a), Self::Constant(b)) => Self::Constant(a + b),
            (Self::Constant(E::ZERO), b) | (b, Self::Constant(E::ZERO)) => b,
            (Self::Register(r, _), _) | (_, Self::Register(r, _)) => {
                r.scalar(Instruction::Add(r.id(self), r.id(rhs)))
            }
        }
    }
}
impl Mul for Value<'_> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Constant(a), Self::Constant(b)) => Self::Constant(a * b),
            (Self::Constant(E::ZERO), _) | (_, Self::Constant(E::ZERO)) => Self::ZERO,
            (Self::Constant(E::ONE), b) | (b, Self::Constant(E::ONE)) => b,
            (Self::Register(r, _), _) | (_, Self::Register(r, _)) => {
                r.scalar(Instruction::Mul(r.id(self), r.id(rhs)))
            }
        }
    }
}
impl AddAssign for Value<'_> {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}
impl MulAssign for Value<'_> {
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}
impl Sum for Value<'_> {
    fn sum<I: Iterator<Item = Self>>(it: I) -> Self {
        it.fold(Self::ZERO, Self::add)
    }
}

impl Scalar for Value<'_> {
    const ZERO: Self = Self::Constant(E::ZERO);
    const ONE: Self = Self::Constant(E::ONE);
    fn constant(value: E) -> Self {
        Self::Constant(value)
    }
    fn eq_kernel(point: &[Self]) -> Vec<Self> {
        match point.iter().find_map(Self::owner) {
            Some(r) => r.vector(Instruction::EqKernel(r.ids(point)), 1 << point.len()),
            None => E::eq_kernel(&Self::constants(point))
                .into_iter()
                .map(Self::constant)
                .collect(),
        }
    }
    fn eq_eval(left: &[Self], right: &[Self]) -> Self {
        assert_eq!(left.len(), right.len());
        left.iter()
            .zip(right)
            .fold(Self::ONE, |w, (&a, &b)| w * (Self::ONE + a + b))
    }
    fn dot(left: &[Self], right: &[Self]) -> Self {
        assert_eq!(left.len(), right.len());
        match left.iter().chain(right).find_map(Self::owner) {
            Some(r) => r.scalar(Instruction::Dot(r.ids(left), r.ids(right))),
            None => Self::constant(E::dot(&Self::constants(left), &Self::constants(right))),
        }
    }
    fn poly_eval(coefficients: &[Self], point: Self) -> Self {
        coefficients
            .iter()
            .rev()
            .fold(Self::ZERO, |acc, &c| acc * point + c)
    }
    fn multilinear_eval(table: &[Self], point: &[Self]) -> Self {
        if !(point.len() < usize::BITS as usize && table.len() == 1 << point.len()) {
            crate::error::must_not_happen(crate::ErrorPath::ComponentExtraction, "multilinear dimension");
        }
        match table.iter().chain(point).find_map(Self::owner) {
            Some(r) => r.scalar(Instruction::Mle(r.ids(table), r.ids(point))),
            None => Self::constant(E::multilinear_eval(
                &Self::constants(table),
                &Self::constants(point),
            )),
        }
    }
    fn keccak_transpose(weights: &[Self]) -> Vec<Self> {
        assert_eq!(weights.len(), 1600);
        match weights.iter().find_map(Self::owner) {
            Some(r) => r.vector(Instruction::KeccakTranspose(r.ids(weights)), 1600),
            None => E::keccak_transpose(&Self::constants(weights))
                .into_iter()
                .map(Self::constant)
                .collect(),
        }
    }
}
