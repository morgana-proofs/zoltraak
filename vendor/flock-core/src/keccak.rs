//! Compact Keccak-f[1600] relation with implicit intermediate states.
//! Restored from upstream Flock c2d0c2485a54f7b7694e19f4f59730ffde3405cf,
//! r1cs_hashes/keccak.rs, MIT OR Apache-2.0. The encoder in flock-prover
//! reuses this exact walker; no dense substituted matrices are materialized.
use crate::field::F128;
use crate::lincheck::LincheckCircuit;
pub const STATE_BITS: usize = 1600;
pub const N_LANES: usize = 25;
pub const LANE_BITS: usize = 64;
pub const STATE_SIZE_BITS: usize = 1600;
pub const N_T: usize = 24;
pub const K_LOG: usize = 16;
pub const K: usize = 1 << K_LOG;
pub const SLOT_BITS: usize = 2048;
pub const STATE0_BIT_BASE: usize = 0;
pub const STATE24_BIT_BASE: usize = SLOT_BITS;
pub const Z_CONST: usize = 4096;
pub const T_PACKED_BIT_BASE: usize = 4160;
pub const USEFUL_BITS: usize = 42560;

const RHO_OFFSETS: [[u32; 5]; 5] = [
    [0, 36, 3, 41, 18],
    [1, 44, 10, 45, 2],
    [62, 6, 43, 15, 61],
    [28, 55, 25, 21, 56],
    [27, 20, 39, 8, 14],
];
pub const ROUND_CONSTANTS: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808A,
    0x8000000080008000,
    0x000000000000808B,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008A,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000A,
    0x000000008000808B,
    0x800000000000008B,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800A,
    0x800000008000000A,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

pub fn state_idx(x: usize, y: usize, z: usize) -> usize {
    debug_assert!(x < 5 && y < 5 && z < 64);
    x + 5 * y + 25 * z
}

pub fn theta_rho_pi_preimage(x: usize, y: usize, z: usize) -> [usize; 11] {
    // π: B[x, y, z] = A_ρ[(x + 3y) mod 5, x, z]
    // ρ: A_ρ[a, b, c] = A_θ[a, b, (c − r[a][b]) mod 64]
    // θ: A_θ[a, b, c] = A[a, b, c]
    //                  ⊕ ⊕_{y'} A[(a−1) mod 5, y', c]
    //                  ⊕ ⊕_{y'} A[(a+1) mod 5, y', (c−1) mod 64]
    let a = (x + 3 * y) % 5;
    let b = x;
    let r = (RHO_OFFSETS[a][b] as usize) % 64;
    let c = (z + 64 - r) % 64;
    let c_prev = (c + 63) % 64;
    let a_minus = (a + 4) % 5;
    let a_plus = (a + 1) % 5;

    let mut bits = [0usize; 11];
    bits[0] = state_idx(a, b, c);
    for yp in 0..5 {
        bits[1 + yp] = state_idx(a_minus, yp, c);
    }
    for yp in 0..5 {
        bits[6 + yp] = state_idx(a_plus, yp, c_prev);
    }
    bits
}

fn state_u64_base(r: usize) -> usize {
    match r {
        0 => STATE0_BIT_BASE / LANE_BITS,
        24 => STATE24_BIT_BASE / LANE_BITS,
        _ => panic!("keccak_chain only materializes state_0 and state_24, got r={r}"),
    }
}

fn t_u64_base(r: usize) -> usize {
    debug_assert!(r < N_T);
    (T_PACKED_BIT_BASE / LANE_BITS) + r * N_LANES
}

fn within_lane_contiguous(j: usize) -> usize {
    let lane_xy = j % N_LANES;
    let z_in_lane = j / N_LANES;
    LANE_BITS * lane_xy + z_in_lane
}

pub fn z_pos_state(r: usize, j: usize) -> usize {
    debug_assert!(j < STATE_BITS);
    match r {
        0 => STATE0_BIT_BASE + within_lane_contiguous(j),
        24 => STATE24_BIT_BASE + within_lane_contiguous(j),
        _ => panic!("keccak_chain only materializes state_0 and state_24, got r={r}"),
    }
}

pub fn z_pos_t(r: usize, j: usize) -> usize {
    debug_assert!(r < N_T);
    debug_assert!(j < STATE_BITS);
    T_PACKED_BIT_BASE + r * STATE_SIZE_BITS + within_lane_contiguous(j)
}

pub fn apply_phi_t(v: &[F128]) -> Vec<F128> {
    debug_assert_eq!(v.len(), STATE_BITS);
    let mut permuted = vec![F128::ZERO; STATE_BITS];
    let mut columns = [[F128::ZERO; 5]; 64];
    for z in 0..64 {
        for y in 0..5 {
            for x in 0..5 {
                let v = v[state_idx(
                    y,
                    (2 * x + 3 * y) % 5,
                    (z + RHO_OFFSETS[x][y] as usize) % 64,
                )];
                permuted[state_idx(x, y, z)] = v;
                columns[z][x] += v;
            }
        }
    }
    let mut out = vec![F128::ZERO; STATE_BITS];
    for z in 0..64 {
        for y in 0..5 {
            for x in 0..5 {
                let i = state_idx(x, y, z);
                out[i] = permuted[i] + columns[z][(x + 1) % 5] + columns[(z + 1) % 64][(x + 4) % 5];
            }
        }
    }

    out
}

pub fn apply_phi_bool(v: &[bool; STATE_BITS]) -> [bool; STATE_BITS] {
    let mut out = [false; STATE_BITS];
    for s_out in 0..STATE_BITS {
        let z_p = s_out / N_LANES;
        let xy = s_out % N_LANES;
        let y_p = xy / 5;
        let x_p = xy % 5;
        let preim = theta_rho_pi_preimage(x_p, y_p, z_p);
        let mut bit = false;
        for &s_in in preim.iter() {
            bit ^= v[s_in];
        }
        out[s_out] = bit;
    }
    out
}

fn constant_states() -> &'static [[bool; STATE_BITS]; 25] {
    static STATES: std::sync::OnceLock<[[bool; STATE_BITS]; 25]> = std::sync::OnceLock::new();
    STATES.get_or_init(|| {
        let mut states = [[false; STATE_BITS]; 25];
        for r in 0..24 {
            states[r + 1] = apply_phi_bool(&states[r]);
            for z in 0..64 {
                if ROUND_CONSTANTS[r] >> z & 1 != 0 {
                    states[r + 1][state_idx(0, 0, z)] ^= true;
                }
            }
        }
        states
    })
}

pub struct KeccakLincheckCircuit;

impl LincheckCircuit for KeccakLincheckCircuit {
    fn n_cols(&self) -> usize {
        K
    }

    /// Pin the constant cell to 1 across all blocks. Requires the witness to fill
    /// padding blocks with valid keccak computations (constant = 1) — see
    /// [`generate_witness_with_ab_packed_and_lincheck`] and docs/const-wire-pin.md.
    fn const_pin_col(&self) -> Option<usize> {
        Some(Z_CONST)
    }

    fn fold_alpha_batched(&self, alpha: F128, eq_inner: &[F128]) -> Vec<F128> {
        assert_eq!(eq_inner.len(), K, "eq_inner length must equal n_cols = K");
        let mut comb = vec![F128::ZERO; K];

        // ---- Row 0 (const): A = [Z_CONST], B = [Z_CONST].
        let e0 = eq_inner[Z_CONST];
        comb[Z_CONST] += alpha * e0;
        comb[Z_CONST] += e0;

        // ---- state_0 input self-loops: A = [row], B = [Z_CONST].
        for j in 0..STATE_BITS {
            let row = z_pos_state(0, j);
            let e = eq_inner[row];
            comb[row] += alpha * e;
            comb[Z_CONST] += e;
        }

        // ---- state_24 pin rows: A = L_24[j], B = [Z_CONST].
        let mut vec_pin: Vec<F128> = vec![F128::ZERO; STATE_BITS];
        let mut sum_eq_pin = F128::ZERO;
        for j in 0..STATE_BITS {
            let row = z_pos_state(24, j);
            let e = eq_inner[row];
            vec_pin[j] = e;
            sum_eq_pin += e;
        }
        comb[Z_CONST] += sum_eq_pin; // B-side from pin's B = [Z_CONST]

        // ---- t-AND rows: build per-round χ marginals on state_r positions.
        let mut chi_a: Vec<Vec<F128>> = (0..N_T).map(|_| vec![F128::ZERO; STATE_BITS]).collect();
        let mut chi_b: Vec<Vec<F128>> = (0..N_T).map(|_| vec![F128::ZERO; STATE_BITS]).collect();
        let mut sum_eq_t = F128::ZERO;

        for r in 0..N_T {
            let mut a = vec![F128::ZERO; STATE_BITS];
            let mut b = a.clone();
            for z in 0..64 {
                for y in 0..5 {
                    for x in 0..5 {
                        let e = eq_inner[z_pos_t(r, state_idx(x, y, z))];
                        sum_eq_t += e;
                        a[state_idx((x + 1) % 5, y, z)] = e;
                        b[state_idx((x + 2) % 5, y, z)] = e;
                    }
                }
            }
            chi_a[r] = apply_phi_t(&a);
            chi_b[r] = apply_phi_t(&b);
        }
        comb[Z_CONST] += alpha * sum_eq_t;

        // ---- Round-constant accumulation. After loop rc = RC_24.
        let constants = constant_states();
        let mut rc_a = F128::ZERO;
        let mut rc_b = F128::ZERO;
        for r in 0..N_T {
            for s in 0..STATE_BITS {
                if constants[r][s] {
                    rc_a += chi_a[r][s];
                    rc_b += chi_b[r][s];
                }
            }
        }
        let mut rc_pin = F128::ZERO;
        for s in 0..STATE_BITS {
            if constants[N_T][s] {
                rc_pin += vec_pin[s];
            }
        }
        comb[Z_CONST] += alpha * rc_a;
        comb[Z_CONST] += rc_b;
        comb[Z_CONST] += alpha * rc_pin;

        // ---- Transpose recurrence, A side. Starts at K^A_24 = vec_pin.
        // Step 1: scatter K^A_24 → t_23 col.
        let t23_base = t_u64_base(N_T - 1);
        for s in 0..STATE_BITS {
            let pos = (t23_base + s % N_LANES) * LANE_BITS + (s / N_LANES);
            comb[pos] += alpha * vec_pin[s];
        }
        // Step 2: K^A_23 = φᵀ(K^A_24) ⊕ χ_{23,A}.
        let mut k_a = apply_phi_t(&vec_pin);
        for s in 0..STATE_BITS {
            k_a[s] += chi_a[N_T - 1][s];
        }
        // Step 3: standard recurrence for r ∈ {23..1}.
        for r in (1..N_T).rev() {
            let t_base = t_u64_base(r - 1);
            for s in 0..STATE_BITS {
                let pos = (t_base + s % N_LANES) * LANE_BITS + (s / N_LANES);
                comb[pos] += alpha * k_a[s];
            }
            let mut new_k = apply_phi_t(&k_a);
            for s in 0..STATE_BITS {
                new_k[s] += chi_a[r - 1][s];
            }
            k_a = new_k;
        }
        let s0_base = state_u64_base(0);
        for s in 0..STATE_BITS {
            let pos = (s0_base + s % N_LANES) * LANE_BITS + (s / N_LANES);
            comb[pos] += alpha * k_a[s];
        }

        // ---- Transpose recurrence, B side. K^B_24 = 0, so K^B_23 = χ_{23,B}
        // — same starting point as `keccak`. Pin row doesn't contribute to
        // t_23 col on B side.
        let mut k_b = chi_b[N_T - 1].clone();
        for r in (1..N_T).rev() {
            let t_base = t_u64_base(r - 1);
            for s in 0..STATE_BITS {
                let pos = (t_base + s % N_LANES) * LANE_BITS + (s / N_LANES);
                comb[pos] += k_b[s];
            }
            let mut new_k = apply_phi_t(&k_b);
            for s in 0..STATE_BITS {
                new_k[s] += chi_b[r - 1][s];
            }
            k_b = new_k;
        }
        for s in 0..STATE_BITS {
            let pos = (s0_base + s % N_LANES) * LANE_BITS + (s / N_LANES);
            comb[pos] += k_b[s];
        }

        comb
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fast_transpose_matches_every_column_of_the_original_preimage_matrix() {
        for j in 0..STATE_BITS {
            let mut input = vec![F128::ZERO; STATE_BITS];
            input[j] = F128::ONE;
            let mut expected = vec![F128::ZERO; STATE_BITS];
            for i in theta_rho_pi_preimage(j % 25 % 5, j % 25 / 5, j / 25) {
                expected[i] += F128::ONE;
            }
            assert_eq!(apply_phi_t(&input), expected, "column {j}");
        }
    }
}
