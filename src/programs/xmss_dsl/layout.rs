pub(in crate::programs) const ROOT: usize = 0;
pub(in crate::programs) const BATCH: usize = 1;
pub(in crate::programs) const BATCH_DONE: usize = 2;
pub(in crate::programs) const VERIFY: usize = 3;
pub(in crate::programs) const CHAIN: usize = 4;
pub(in crate::programs) const WOTS: usize = 8;
pub(in crate::programs) const WOTS_BLOCK: usize = 9;
pub(in crate::programs) const WOTS_DONE: usize = 10;
pub(in crate::programs) const PATH: usize = 11;
pub(in crate::programs) const PATH_DONE: usize = 12;
pub(in crate::programs) const FIRST: usize = 13;
pub(in crate::programs) const CARRY: usize = 14;
pub(in crate::programs) const PLAIN: usize = 15;
pub(in crate::programs) const FINISH: usize = 16;
pub(in crate::programs) const SHORT: usize = 17;
pub(in crate::programs) const FULL: usize = 18;
pub(in crate::programs) const PERMUTATION: usize = 19;

// Each block supplies the next 17 rate words of the WOTS leaf hash. The first
// rate block also contains the four-word prefix; alternate blocks carry one
// endpoint word left over from a pair. The final block takes six more endpoints
// in the one-layer scheme and only pending data and padding in the legacy scheme.
pub(in crate::programs) const CHAIN_STARTS: [usize; 8] = [0, 7, 15, 24, 32, 41, 49, 58];
pub(in crate::programs) const CHAIN_COUNTS: [usize; 8] = [7, 8, 9, 8, 9, 8, 9, 0];
pub(in crate::programs) const FORMATTERS: [usize; 8] =
    [FIRST, CARRY, PLAIN, CARRY, PLAIN, CARRY, PLAIN, FINISH];
pub(in crate::programs) const fn block_successor(block: usize) -> usize {
    if block + 1 == FORMATTERS.len() {
        WOTS_DONE
    } else {
        WOTS_BLOCK
    }
}
pub(in crate::programs) const fn sponge_return(block: usize) -> usize {
    if block + 1 == FORMATTERS.len() {
        WOTS_DONE
    } else {
        FULL
    }
}

pub(super) const SINGLE_COUNTS: [usize; 8] = [7, 8, 9, 8, 9, 8, 9, 6];
