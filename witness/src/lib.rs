//! Emitted witness kernels and the host interface for advice, calls, and frames.

extern crate self as zoltraak_witness;
pub mod scheduler;
pub mod cached;
#[cfg(not(feature = "fast-field"))]
pub use leanvm_verifier::{E, K};
#[cfg(feature = "fast-field")]
pub use primitives::field::{F64 as K, F128 as E};

#[derive(Clone, Copy, Debug)]
pub enum NativeError {
    InvalidTarget,
    InvalidArguments,
    ZeroInverse,
}

pub trait NativeHost {
    type Error: From<NativeError>;

    fn advice(
        &mut self,
        owner: u32,
        site: &'static str,
        args: &[u64],
        out: &mut [u64],
    ) -> Result<(), Self::Error>;

    fn external(
        &mut self,
        owner: u32,
        target: u32,
        args: &[u64],
        out: &mut [u64],
    ) -> Result<(), Self::Error>;

    fn push_frame(&mut self, component: u32, frame: Vec<u64>);
}

#[rustfmt::skip]
pub mod xmss_legacy;
#[rustfmt::skip]
pub mod xmss_1_layer;
#[rustfmt::skip]
pub mod xmss_batch;

#[cfg(feature = "fast-field")]
#[rustfmt::skip]
pub mod recursive;
