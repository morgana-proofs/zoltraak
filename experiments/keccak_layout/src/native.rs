use crate::{PACKS_PER_STATE, State};

pub struct Cache {
    pub n: usize,
    states: Vec<State>,
}

impl Cache {
    pub fn generate(inputs: &[State]) -> Self {
        let _span = tracing::info_span!("Flat witness").entered();
        let mut states = primitives::uninit_vec(24 * inputs.len());
        keccak256::__trace_native(inputs, &mut states);
        Self {
            n: inputs.len(),
            // SAFETY: the donor trace helper writes every word of every round.
            states: unsafe { primitives::assume_init_vec(states) },
        }
    }
    #[inline]
    pub fn round(&self, r: usize) -> &[State] {
        &self.states[r * self.n..][..self.n]
    }
    pub fn bytes(&self) -> usize {
        self.states.len() * size_of::<State>()
    }
    pub fn state_mut(&mut self, r: usize, i: usize) -> &mut State {
        &mut self.states[r * self.n + i]
    }
}

#[inline]
pub fn output_word(u: &State, round: usize, lane: usize) -> u64 {
    let row = 5 * (lane / 5);
    u[lane]
        ^ (!u[row + (lane + 1) % 5] & u[row + (lane + 2) % 5])
        ^ if lane == 0 { keccak256::RC[round] } else { 0 }
}

/// Decode only the current state's16-bit slices. No expanded layer cache.
#[inline]
pub fn expand(u: &State, out: &mut [u32; PACKS_PER_STATE]) {
    for block in 0..3 {
        let words: &[u64; 8] = u[8 * block..][..8].try_into().unwrap();
        out[32 * block..][..32].copy_from_slice(&donor::kernels::embed(words));
    }
    let mut tail = [0u64; 8];
    tail[0] = u[24];
    out[96..].copy_from_slice(&donor::kernels::embed(&tail));
}

#[inline]
pub fn along_lane(lane: usize, k: usize) -> usize {
    5 * (lane / 5) + (lane + k) % 5
}

#[inline]
pub fn block_views(u: &[u32; PACKS_PER_STATE], block: usize) -> [[u32; 32]; 3] {
    let mut out = [[0u32; 32]; 3];
    out[0].copy_from_slice(&u[32 * block..][..32]);
    for k in 0..8 {
        let lane = 8 * block + k;
        if lane < 25 {
            for (side, out) in out.iter_mut().enumerate().skip(1) {
                out[4 * k..][..4].copy_from_slice(&u[4 * along_lane(lane, side)..][..4]);
            }
        }
    }
    out
}

/// Borrow the current lane packs; gather only a shifted chi view when needed.
#[inline]
pub fn group_view<'a>(
    u: &'a [u32; 128],
    group: usize,
    side: usize,
    scratch: &'a mut [u32; 16],
) -> &'a [u32; 16] {
    if side == 0 {
        return u[16 * group..][..16].try_into().unwrap();
    }
    scratch.fill(0);
    for k in 0..4 {
        let lane = 4 * group + k;
        if lane < 25 {
            scratch[4 * k..][..4].copy_from_slice(&u[4 * along_lane(lane, side)..][..4]);
        }
    }
    scratch
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn native_trace_and_expansion_match_every_round() {
        let (inputs, outputs) = crate::fixtures(7, 0x1234);
        let cache = Cache::generate(&inputs);
        for (i, input) in inputs.iter().enumerate() {
            let mut state = *input;
            for r in 0..24 {
                let bits = (0..1600)
                    .map(|j| state[j / 64] >> (j % 64) & 1 != 0)
                    .collect::<Vec<_>>();
                let mut linear = vec![false; 1600];
                keccak256::positions::linear(&bits, &mut linear, |a, b| a ^ b);
                let u = &cache.round(r)[i];
                for j in 0..1600 {
                    assert_eq!(u[j / 64] >> (j % 64) & 1 != 0, linear[j]);
                }
                let mut expanded = [0u32; 128];
                expand(u, &mut expanded);
                for (q, &poly) in expanded.iter().enumerate() {
                    let bits = if q < 100 {
                        (u[q / 4] >> (16 * (q % 4))) as u16
                    } else {
                        0
                    };
                    assert_eq!(poly, donor::rmfe::RMFE.embed(bits));
                }
                state = std::array::from_fn(|lane| output_word(u, r, lane));
            }
            assert_eq!(state, outputs[i]);
        }
    }
}
