// Extracted from flock-core pcs/jagged.rs (MIT OR Apache-2.0).
// Only field and equality-table names change. Source recorded in UPSTREAM.
use crate::E;
use crate::transcript::{ZERO, ONE, eq_kernel};

/// Bit `layer` of the field "point" `z`: the coordinate `z[layer]` if present,
/// else `ZERO` (the variable is pinned to 0 — i.e. zero-padded).
#[inline]
fn point_bit(z: &[E], layer: usize) -> E {
    if layer < z.len() {
        z[layer]
    } else {
        ZERO
    }
}

/// Bit `layer` of the integer `t`, as a field element.
#[inline]
fn int_bit(t: u64, layer: usize) -> E {
    if (t >> layer) & 1 == 1 {
        ONE
    } else {
        ZERO
    }
}

/// Width-4 branching-program transition for `g(a,b,c,d) = [b<d ∧ b=a+c]`,
/// reading one bit position (LSB→MSB). Input bits: `row=a`, `index=b`,
/// `curr=c`, `next=d`. `state = carry + 2·comparison`. Returns the next state
/// index, or `None` on the rejecting sink (addition inconsistency).
#[inline]
fn transition(row: bool, index: bool, curr: bool, next: bool, state: usize) -> Option<usize> {
    let carry = state & 1;
    let comparison = (state >> 1) & 1;
    // Addition check: index bit must equal LSB of (row + carry + curr).
    let sum = row as usize + carry + curr as usize;
    if (index as usize) != (sum & 1) {
        return None;
    }
    let new_carry = sum >> 1;
    // i < t_{c+1}: if this bit of index and next agree, defer; else the higher
    // bit decides (less-than iff next=1, index=0).
    let new_comparison = if index == next {
        comparison
    } else {
        next as usize
    };
    Some(new_carry + (new_comparison << 1))
}

// The two boundary states are `pub`: the recursion circuit's in-circuit
// anchor verifier chains the same 4-state DP (`assist_sparse_transitions`)
// and needs the seed/read-out indices — see the transcription work in
// `flock-prover/tests/`.
pub const STATE_INITIAL: usize = 0; // carry=0, comparison=0
pub const STATE_SUCCESS: usize = 2; // carry=0, comparison=1

/// Multilinear extension `ĝ(z_r, z_i, c, d)` of the branching program, with
/// the per-layer height coordinates supplied by `cd(layer)` as arbitrary field
/// values. Holmgren–Rothblum layer-by-layer DP over the 4 reachable states;
/// `O(m)` field ops.
fn g_hat_eval_cd(
    z_row: &[E],
    z_index: &[E],
    m: usize,
    cd: impl Fn(usize) -> (E, E),
) -> E {
    // dp[s] = weight, over already-processed (upper) layers, of reaching the
    // accepting sink from state `s`. Seed the accepting state, peel layers from
    // MSB down to LSB, and read off the initial state.
    let mut dp = [ZERO; 4];
    dp[STATE_SUCCESS] = ONE;
    for layer in (0..=m).rev() {
        let (c, d) = cd(layer);
        let eq16 = eq_kernel(&[point_bit(z_row, layer), point_bit(z_index, layer), c, d]);
        let mut new_dp = [ZERO; 4];
        for (s, slot) in new_dp.iter_mut().enumerate() {
            let mut acc = ZERO;
            for (idx, &w) in eq16.iter().enumerate() {
                // idx bit 0 = row, 1 = index, 2 = curr (t_c), 3 = next (t_next).
                let row = idx & 1 != 0;
                let index = (idx >> 1) & 1 != 0;
                let curr = (idx >> 2) & 1 != 0;
                let next = (idx >> 3) & 1 != 0;
                if let Some(out) = transition(row, index, curr, next, s) {
                    acc += w * dp[out];
                }
            }
            *slot = acc;
        }
        dp = new_dp;
    }
    dp[STATE_INITIAL]
}

/// [`g_hat_eval_cd`] specialized to boolean cumulative heights `t_c, t_next`.
pub(super) fn g_hat_eval(z_row: &[E], z_index: &[E], t_c: u64, t_next: u64, m: usize) -> E {
    g_hat_eval_cd(z_row, z_index, m, |layer| {
        (int_bit(t_c, layer), int_bit(t_next, layer))
    })
}
