//! Runtime interfaces for compiled witness generation.

pub mod cached;
pub mod scheduler;

#[cfg(all(feature = "field", not(feature = "fast-field")))]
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

    /// Collect a native frame, retaining the caller for host state handoffs.
    fn push_native_frame(&mut self, _owner: u32, component: u32, frame: Vec<u64>) {
        self.push_frame(component, frame);
    }
}

#[cfg(feature = "keccak")]
pub fn keccak_f_frame(input: [u64; 25]) -> [u64; 50] {
    let mut output = input;
    tracing::info_span!("Keccak evaluation").in_scope(|| keccak256::keccak_f(&mut output));
    let mut frame = [0; 50];
    frame[..25].copy_from_slice(&output);
    frame[25..].copy_from_slice(&input);
    frame
}
