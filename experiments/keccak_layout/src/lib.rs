//! Isolated Keccak oracle-reduction experiment. No RCS or PCS integration.

pub mod baseline;
pub mod flat;
pub mod kernels;
pub mod native;
pub mod protocol;
pub mod verify;

pub use primitives::field::{F64, F128};
pub type State = [u64; 25];

pub const BITS: usize = 1600;
pub const POSITION_VARS: usize = 11;
pub const PACK_VARS: usize = POSITION_VARS - 4;
pub const PACKS_PER_STATE: usize = 128;
pub const REAL_PACKS: usize = 100;

#[inline]
pub fn instance_vars(n: usize) -> usize {
    n.max(512).next_power_of_two().ilog2() as usize
}

#[inline]
pub fn scalar(x: F128) -> verifier::E {
    verifier::E::new(x.c0, x.c1)
}

#[inline]
pub fn native_scalar(x: verifier::E) -> F128 {
    F128::new(x.c0, x.c1)
}

pub fn fixtures(n: usize, seed: u64) -> (Vec<State>, Vec<State>) {
    let mut rng = seed;
    let inputs = (0..n)
        .map(|_| {
            std::array::from_fn(|_| {
                rng = rng.wrapping_add(0x9e3779b97f4a7c15);
                let mut z = rng;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
                z ^ (z >> 31)
            })
        })
        .collect::<Vec<_>>();
    let mut outputs = inputs.clone();
    keccak256::keccak_f_many(&mut outputs);
    (inputs, outputs)
}
