// Each block supplies the next 17 rate words of the WOTS leaf hash. The first
// rate block also contains the four-word prefix; alternate blocks carry one
// endpoint word left over from a pair. The final block takes six more endpoints.
pub(in crate::programs) const CHAIN_STARTS: [usize; 8] = [0, 7, 15, 24, 32, 41, 49, 58];
pub(super) const SINGLE_COUNTS: [usize; 8] = [7, 8, 9, 8, 9, 8, 9, 6];
