// SPDX-License-Identifier: MIT OR Apache-2.0
//! Unprojected Boolean R1CS products, A*B + embed(1)*C, for 32 RMFE packs.
use donor::rmfe::RMFE;
const PACKS: usize = 32;

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
))]
#[inline(always)]
pub(crate) fn products(a: &[u32; PACKS], b: &[u32; PACKS], c: &[u32; PACKS]) -> [u64; PACKS] {
    use super::clmul::{V, Vector};
    let ones = V::splat(RMFE.ones as u64);
    let mut out = [0u64; PACKS];
    for q in (0..PACKS).step_by(2 * V::N) {
        // SAFETY: q indexes a full vector of packs and the same number of output words.
        unsafe {
            let (a, b, c) = (
                V::load_packs(a.as_ptr().add(q)),
                V::load_packs(b.as_ptr().add(q)),
                V::load_packs(c.as_ptr().add(q)),
            );
            let (even, odd) = (
                a.clmul::<0x00>(b).xor(c.clmul::<0x00>(ones)),
                a.clmul::<0x11>(b).xor(c.clmul::<0x11>(ones)),
            );
            V::store(out.as_mut_ptr().add(q), even.unpacklo(odd));
        }
    }
    out
}

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
pub(crate) use neon::products;
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
mod neon {
    use super::*;
    use core::arch::aarch64::*;
    use primitives::field::gf2_64::aarch64::{pmull_hi_asm as mul_hi, pmull_lo_asm as mul_lo};
    unsafe fn load(p: *const u32) -> uint64x2_t {
        unsafe { vmovl_u32(vld1_u32(p)) }
    }
    #[inline(always)]
    pub(crate) fn products(a: &[u32; PACKS], b: &[u32; PACKS], c: &[u32; PACKS]) -> [u64; PACKS] {
        unsafe {
            let mut out = [0u64; PACKS];
            let ones = vdupq_n_u64(RMFE.ones as u64);
            for q in (0..PACKS).step_by(2) {
                let (a, b, c) = (
                    load(a.as_ptr().add(q)),
                    load(b.as_ptr().add(q)),
                    load(c.as_ptr().add(q)),
                );
                let (even, odd) = (
                    veorq_u64(mul_lo(a, b), mul_lo(c, ones)),
                    veorq_u64(mul_hi(a, b), mul_hi(c, ones)),
                );
                vst1q_u64(out.as_mut_ptr().add(q), vzip1q_u64(even, odd));
            }
            out
        }
    }
}

#[cfg(not(any(
    all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "pclmulqdq"
    ),
    all(target_arch = "aarch64", target_feature = "aes")
)))]
pub(crate) fn products(a: &[u32; PACKS], b: &[u32; PACKS], c: &[u32; PACKS]) -> [u64; PACKS] {
    use primitives::field::gf2_64::mul_wide;
    std::array::from_fn(|q| {
        (mul_wide(a[q] as u64, b[q] as u64) ^ mul_wide(RMFE.ones as u64, c[q] as u64)) as u64
    })
}
