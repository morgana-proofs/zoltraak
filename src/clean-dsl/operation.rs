//! A signature is a tree of byte buffers, arrays and tuples. The same tree
//! holds bytes during evaluation and register numbers during recording.

use super::{Registers, Role, Wire};
use crate::Result;
use std::ops::Range;

/// Define an operation for `affine` or `static_advice`. Numbers specify bits.
/// Each leaf in the body is a little-endian byte array rounded up to whole bytes.
/// `[width; count]` repeats a buffer and tuples can mix widths. A literal
/// `[u8; 3]` still means 24 bits. Generic leaves use `{BITS; BYTES}` with
/// both const parameters checked when the builder binds the signature.
/// Its body must be self-contained or use paths available in emitted Rust.
/// Pass component-specific data explicitly, as buffers or `usize`/`u64` const
/// parameters. A fixed field coefficient can use all 64 bits on any host.
/// The generated constructor returns a reusable [Operation]. Arguments and
/// tuple returns support up to eight fields. Arrays can have any fixed length.
///
/// ```
/// use rcs::clean_dsl::buffer_op;
/// buffer_op! {
///     fn parts(word: 32, flag: 1) -> (16, 3) {
///         ([word[0], word[1]], [word[2] ^ flag[0]])
///     }
/// }
/// let op = parts();
/// assert_eq!((op.evaluate)(([1, 2, 3, 4], [1])), ([1, 2], [2]));
/// ```
#[macro_export]
macro_rules! buffer_op {
    // A leaf carries both constants because stable Rust cannot use arithmetic
    // on a generic parameter as an array length. Literal widths infer the latter.
    (@shape [u8; $len:literal]) => { $crate::clean_dsl::BitBuffer<{8 * $len}, $len> };
    (@shape [$item:tt; $len:expr]) => { [$crate::buffer_op!(@shape $item); $len] };
    (@shape ($($item:tt),* $(,)?)) => { ($($crate::buffer_op!(@shape $item),)*) };
    (@shape {$bits:ident; $len:ident}) => { $crate::clean_dsl::BitBuffer<$bits, $len> };
    (@shape $bits:literal) => {
        $crate::clean_dsl::BitBuffer<$bits, {($bits as usize).div_ceil(8)}>
    };
    (@native $ty:tt) => {
        <$crate::buffer_op!(@shape $ty) as $crate::clean_dsl::Shape>::With<$crate::clean_dsl::Native>
    };
    (@rust [u8; $len:literal]) => { stringify!([u8; $len]) };
    (@rust [$item:tt; $len:expr]) => {
        concat!("[", $crate::buffer_op!(@rust $item), "; ", stringify!($len), "]")
    };
    (@rust ($($item:tt),* $(,)?)) => {
        concat!("(", $($crate::buffer_op!(@rust $item), ",",)* ")")
    };
    (@rust {$bits:ident; $len:ident}) => { stringify!([u8; $len]) };
    (@rust $bits:literal) => { stringify!([u8; ($bits as usize).div_ceil(8)]) };
    (@parameter $n:ident usize) => { $n as u64 };
    (@parameter $n:ident u64) => { $n };
    ($vis:vis fn $name:ident $(<$(const $n:ident : $kind:ident),+ $(,)?>)?
        ($($arg:ident : $ty:tt),* $(,)?) -> $out:tt $body:block
    ) => {
        $vis const fn $name $(<$(const $n: $kind),+>)? ()
            -> $crate::clean_dsl::Operation<($($crate::buffer_op!(@shape $ty),)*), $crate::buffer_op!(@shape $out)>
        {
            #[inline(always)]
            fn invoke $(<$(const $n: $kind),+>)? (($($arg,)*): ($($crate::buffer_op!(@native $ty),)*))
                -> $crate::buffer_op!(@native $out) $body
            $crate::clean_dsl::Operation {
                name: stringify!($name),
                source: concat!(stringify!(fn $name $(<$(const $n: $kind),+>)?), "(",
                    $(stringify!($arg), ": ", $crate::buffer_op!(@rust $ty), ",",)*
                    ") -> ", $crate::buffer_op!(@rust $out), " ", stringify!($body)),
                parameters: &[$($($crate::buffer_op!(@parameter $n $kind),)+)?],
                evaluate: invoke $(::<$($n),+>)?,
            }
        }
    };
}

/// The evaluation function and the emitted definition come from one body.
#[derive(Clone, Copy)]
pub struct Operation<I: Shape, O: Shape> {
    pub name: &'static str,
    pub source: &'static str,
    pub parameters: &'static [u64],
    pub evaluate: fn(I::With<Native>) -> O::With<Native>,
}

pub trait Buffers {
    type Buffer<const N: usize, const BYTES: usize>: Copy;
}

pub struct Native;
impl Buffers for Native {
    type Buffer<const N: usize, const BYTES: usize> = [u8; BYTES];
}

/// Layout shared by operation inputs and outputs. Traverse the buffers in
/// declaration order, independent of Rust's in-memory tuple layout.
pub trait Shape: 'static {
    type With<B: Buffers>: Copy;

    fn read(bytes: &mut &[u8]) -> Self::With<Native>;
    fn write(value: Self::With<Native>, bytes: &mut Vec<u8>);
    fn bind<K: Role>(
        next: &mut impl FnMut(usize) -> Result<Wire<K>>,
    ) -> Result<Self::With<Registers<K>>>;
    fn flatten<K: Role>(regs: Self::With<Registers<K>>, out: &mut Vec<Wire<K>>);
    fn render<K: Role>(regs: Self::With<Registers<K>>) -> String;
}

/// Apply `Into` to each operand in a tuple or array, preserving its shape.
pub trait IntoWires<T> {
    fn into_wires(self) -> T;
}

impl<X: IntoWires<T>, T, const N: usize> IntoWires<[T; N]> for [X; N] {
    fn into_wires(self) -> [T; N] {
        self.map(IntoWires::into_wires)
    }
}

#[derive(Clone, Copy)]
pub struct BitBuffer<const N: usize, const BYTES: usize>;

impl<const N: usize, const BYTES: usize> Shape for BitBuffer<N, BYTES> {
    type With<B: Buffers> = B::Buffer<N, BYTES>;

    fn read(bytes: &mut &[u8]) -> [u8; BYTES] {
        *bytemuck::from_bytes(bytes.split_off(..BYTES).unwrap())
    }

    fn write(mut value: [u8; BYTES], bytes: &mut Vec<u8>) {
        super::mask_high(&mut value, N);
        bytes.extend_from_slice(&value);
    }

    fn bind<K: Role>(next: &mut impl FnMut(usize) -> Result<Wire<K>>) -> Result<K::Typed<N>> {
        const { assert!(BYTES == N.div_ceil(8)) }
        next(N)?.typed::<N>()
    }

    fn flatten<K: Role>(reg: K::Typed<N>, out: &mut Vec<Wire<K>>) {
        out.push(reg.into());
    }

    fn render<K: Role>(reg: K::Typed<N>) -> String {
        // An empty buffer shares its offset with the next buffer. The empty
        // array works as both a pattern and an expression without a binding.
        if N == 0 {
            "[]".into()
        } else {
            let wire: Wire<K> = reg.into();
            format!("v{}_{BYTES}", wire.offset)
        }
    }
}

impl<S: Shape, const N: usize> Shape for [S; N] {
    type With<B: Buffers> = [S::With<B>; N];

    fn read(bytes: &mut &[u8]) -> Self::With<Native> {
        std::array::from_fn(|_| S::read(bytes))
    }

    fn write(value: Self::With<Native>, bytes: &mut Vec<u8>) {
        for item in value {
            S::write(item, bytes);
        }
    }

    fn bind<K: Role>(
        next: &mut impl FnMut(usize) -> Result<Wire<K>>,
    ) -> Result<Self::With<Registers<K>>> {
        let items = (0..N).map(|_| S::bind(next)).collect::<Result<Vec<_>>>()?;
        Ok(items.try_into().unwrap_or_else(|_| unreachable!()))
    }

    fn flatten<K: Role>(regs: Self::With<Registers<K>>, out: &mut Vec<Wire<K>>) {
        for item in regs {
            S::flatten(item, out);
        }
    }

    fn render<K: Role>(regs: Self::With<Registers<K>>) -> String {
        format!("[{}]", regs.map(S::render::<K>).join(", "))
    }
}

macro_rules! tuple {
    ($($t:ident $arg:ident $index:tt),*) => {
        #[allow(clippy::unused_unit)] // The zero-argument case produces ().
        impl<$($t, $arg: IntoWires<$t>),*> IntoWires<($($t,)*)> for ($($arg,)*) {
            fn into_wires(self) -> ($($t,)*) {
                ($(self.$index.into_wires(),)*)
            }
        }

        #[allow(clippy::unused_unit)] // The zero-argument case produces ().
        impl<$($t: Shape),*> Shape for ($($t,)*) {
            type With<Family: Buffers> = ($($t::With<Family>,)*);
            fn read(_bytes: &mut &[u8]) -> Self::With<Native> {
                ($($t::read(_bytes),)*)
            }
            fn write(_value: Self::With<Native>, _bytes: &mut Vec<u8>) {
                $($t::write(_value.$index, _bytes);)*
            }
            fn bind<K: Role>(_next: &mut impl FnMut(usize) -> Result<Wire<K>>) -> Result<Self::With<Registers<K>>> {
                Ok(($($t::bind(_next)?,)*))
            }
            fn flatten<K: Role>(_regs: Self::With<Registers<K>>, _out: &mut Vec<Wire<K>>) {
                $($t::flatten(_regs.$index, _out);)*
            }
            fn render<K: Role>(_regs: Self::With<Registers<K>>) -> String {
                let mut expr = String::from("(");
                $(expr.push_str(&$t::render::<K>(_regs.$index)); expr.push(',');)*
                expr.push(')');
                expr
            }
        }
    };
}
tuple!();
tuple!(A X0 0);
tuple!(A X0 0, B X1 1);
tuple!(A X0 0, B X1 1, C X2 2);
tuple!(A X0 0, B X1 1, C X2 2, D X3 3);
tuple!(A X0 0, B X1 1, C X2 2, D X3 3, E X4 4);
tuple!(A X0 0, B X1 1, C X2 2, D X3 3, E X4 4, F X5 5);
tuple!(A X0 0, B X1 1, C X2 2, D X3 3, E X4 4, F X5 5, G X6 6);
tuple!(A X0 0, B X1 1, C X2 2, D X3 3, E X4 4, F X5 5, G X6 6, H X7 7);

/// Type erasure happens once, after the signature has matched the arguments.
pub(super) struct Applied<K: Role, I: Shape, O: Shape> {
    pub args: I::With<Registers<K>>,
    pub op: Operation<I, O>,
    pub result: O::With<Registers<K>>,
    pub inputs: Vec<Range<usize>>,
    pub outputs: Vec<Range<usize>>,
}

pub(super) trait Call {
    fn run(&self, data: &mut Vec<u8>, args: &mut Vec<u8>);
    fn describe(&self) -> super::AffineMap;
    fn emit(&self, emitter: &mut super::emit::Emitter);
}

impl<K: Role, I: Shape, O: Shape> Call for Applied<K, I, O> {
    fn run(&self, data: &mut Vec<u8>, args: &mut Vec<u8>) {
        args.clear();
        for range in &self.inputs {
            args.extend_from_slice(&data[range.start / 8..range.end.div_ceil(8)]);
        }
        O::write((self.op.evaluate)(I::read(&mut args.as_slice())), data);
    }

    fn describe(&self) -> super::AffineMap {
        super::AffineMap::describe(&self.inputs, &self.outputs, &self.op)
    }

    fn emit(&self, emitter: &mut super::emit::Emitter) {
        emitter.call(
            &self.op,
            I::render::<K>(self.args),
            O::render::<K>(self.result),
        );
        for range in &self.outputs {
            emitter.mask(range.start / 8, range.len());
        }
    }
}
