//! The builder stores widths in bits. Typed wrappers check that width once.

use super::{Buffers, IntoWires};
use crate::{Error, Result};
use std::marker::PhantomData;
use std::sync::atomic::{AtomicUsize, Ordering};

// Byte offsets are local to one build.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Scope(usize);

impl Scope {
    pub(super) fn fresh() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        Self(NEXT.fetch_add(1, Ordering::Relaxed))
    }

    pub(super) fn check(self, other: Self) -> Result<()> {
        if self != other {
            return Err(Error::Description(
                "wire belongs to a different component build".into(),
            ));
        }
        Ok(())
    }
}

/// Associate each builder role with its named, fixed-width Rust wrapper.
pub trait Role: Copy + 'static {
    type Typed<const N: usize>: Copy + TryFrom<Wire<Self>, Error = Error> + Into<Wire<Self>>;
}

/// A wire of any bit width. The role K still restricts which operations can use it.
#[derive(Clone, Copy)]
pub struct Wire<K> {
    pub(super) offset: usize,
    pub(super) bits: usize,
    pub(super) scope: Scope,
    role: PhantomData<K>,
}

impl<K> Wire<K> {
    pub(super) fn at(offset: usize, bits: usize, scope: Scope) -> Self {
        Self {
            offset,
            bits,
            scope,
            role: PhantomData,
        }
    }

    pub fn bits(&self) -> usize {
        self.bits
    }

    pub fn bytes(&self) -> usize {
        self.bits.div_ceil(8)
    }

    pub(super) fn range(&self) -> std::ops::Range<usize> {
        self.offset * 8..self.offset * 8 + self.bits
    }
}

impl<K: Role> Wire<K> {
    pub fn typed<const N: usize>(self) -> Result<K::Typed<N>> {
        self.try_into()
    }
}

pub struct Registers<K>(PhantomData<K>);
impl<K: Role> Buffers for Registers<K> {
    type Buffer<const N: usize, const BYTES: usize> = K::Typed<N>;
}

macro_rules! role {
    ($(#[$doc:meta])* $role:ident $id:ident $typed:ident $short:ident) => {
        #[derive(Clone, Copy)]
        pub struct $role;
        pub type $id = Wire<$role>;

        $(#[$doc])*
        #[repr(transparent)]
        #[derive(Clone, Copy)]
        pub struct $typed<const N: usize>($id);
        pub type $short<const N: usize> = $typed<N>;

        impl Role for $role {
            type Typed<const N: usize> = $typed<N>;
        }

        impl<const N: usize> TryFrom<$id> for $typed<N> {
            type Error = Error;
            fn try_from(wire: $id) -> Result<Self> {
                if wire.bits != N {
                    return Err(Error::Description(format!("expected {N} bits, got {}", wire.bits)));
                }
                Ok(Self(wire))
            }
        }

        impl<K, const N: usize> From<$typed<N>> for Wire<K>
        where $id: Into<Wire<K>> {
            fn from(typed: $typed<N>) -> Self {
                typed.0.into()
            }
        }

        impl<const N: usize, X: Into<$typed<N>>> IntoWires<$typed<N>> for X {
            fn into_wires(self) -> $typed<N> {
                self.into()
            }
        }
    };
}

role!(
    /// Input or private temporary available to advice.
    Value ValueId Val V
);
role!(
    /// Allocated witness or a view of part of one.
    Source WitnessId Src W
);
role!(
    /// Affine expression over witness bits.
    Affine AffineId Aff A
);
role!(
    /// A constraint operand that can also be joined into a wider terminal.
    Terminal TerminalId Tgt T
);

macro_rules! conversion {
    ($from:ident $src:ident => $to:ident $dst:ident) => {
        impl From<$from> for $to {
            fn from(w: $from) -> Self {
                Self::at(w.offset, w.bits, w.scope)
            }
        }
        impl<const N: usize> From<$src<N>> for $dst<N> {
            fn from(w: $src<N>) -> Self {
                Self(w.0.into())
            }
        }
    };
}
conversion!(WitnessId Src => AffineId Aff);
conversion!(WitnessId Src => TerminalId Tgt);
conversion!(AffineId Aff => TerminalId Tgt);
conversion!(WitnessId Src => ValueId Val);
conversion!(AffineId Aff => ValueId Val);

macro_rules! widths {
    ($($v:ident $w:ident $a:ident $t:ident = $bits:literal),* $(,)?) => {$(
        pub type $v = Val<$bits>;
        pub type $w = Src<$bits>;
        pub type $a = Aff<$bits>;
        pub type $t = Tgt<$bits>;
    )*};
}
widths!(
    V1 W1 A1 T1 = 1,
    V2 W2 A2 T2 = 2,
    V4 W4 A4 T4 = 4,
    V8 W8 A8 T8 = 8,
    V16 W16 A16 T16 = 16,
    V32 W32 A32 T32 = 32,
    V64 W64 A64 T64 = 64,
    V128 W128 A128 T128 = 128,
    V256 W256 A256 T256 = 256,
);
