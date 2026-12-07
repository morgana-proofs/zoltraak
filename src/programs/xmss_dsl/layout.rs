use crate::{literal_id, programs::xmss_dsl::circuit::{self as components, REGISTRY}};

// Each block supplies the next 17 rate words of the WOTS leaf hash. The first
// rate block also contains the four-word prefix; alternate blocks carry one
// endpoint word left over from a pair. The final block takes six more endpoints
// in the one-layer scheme and only pending data and padding in the legacy scheme.
pub(in crate::programs) const CHAIN_STARTS: [usize; 8] = [0, 7, 15, 24, 32, 41, 49, 58];
pub(in crate::programs) const CHAIN_COUNTS: [usize; 8] = [7, 8, 9, 8, 9, 8, 9, 0];
pub(in crate::programs) const FORMATTERS: [usize; 8] =
    [literal_id!(REGISTRY; components::leaf_first), literal_id!(REGISTRY; components::leaf_carry), literal_id!(REGISTRY; components::leaf_plain), literal_id!(REGISTRY; components::leaf_carry), literal_id!(REGISTRY; components::leaf_plain), literal_id!(REGISTRY; components::leaf_carry), literal_id!(REGISTRY; components::leaf_plain), literal_id!(REGISTRY; components::leaf_finish)];
pub(in crate::programs) const fn block_successor(block: usize) -> usize {
    if block + 1 == FORMATTERS.len() {
        literal_id!(REGISTRY; components::wots_done)
    } else {
        literal_id!(REGISTRY; components::wots_block)
    }
}
pub(in crate::programs) const fn sponge_return(block: usize) -> usize {
    if block + 1 == FORMATTERS.len() {
        literal_id!(REGISTRY; components::wots_done)
    } else {
        literal_id!(REGISTRY; components::sponge_full)
    }
}

pub(super) const SINGLE_COUNTS: [usize; 8] = [7, 8, 9, 8, 9, 8, 9, 6];
