use crate::{F64, F128, State, instance_vars};
use primitives::field::F128Unreduced;
use primitives::transcript::ProverState;
use verifier::Digest;

pub const FLAT_LABEL: &[u8] = b"keccak-layout/flat/v1";
pub const LEAN_LABEL: &[u8] = b"keccak-layout/leanvm/v1";

pub fn lean_label(depth: usize) -> std::borrow::Cow<'static, [u8]> {
    if depth == 24 {
        std::borrow::Cow::Borrowed(LEAN_LABEL)
    } else {
        std::borrow::Cow::Owned(format!("keccak-layout/leanvm/depth{depth}/v1").into_bytes())
    }
}

pub fn fixture_digest(inputs: &[State], outputs: &[State]) -> Digest {
    assert_eq!(inputs.len(), outputs.len());
    let mut hash = keccak256::Hasher::new();
    hash.update(&(inputs.len() as u64).to_le_bytes());
    for state in inputs.iter().chain(outputs) {
        for word in state {
            hash.update(&word.to_le_bytes());
        }
    }
    Digest(hash.finalize())
}

pub fn transcript(label: &[u8], statement: Digest) -> ProverState {
    ProverState::new(Digest(keccak256::hash(label)).words(), statement.words())
}

pub fn zero_output() -> State {
    static ZERO: std::sync::LazyLock<State> = std::sync::LazyLock::new(|| {
        let mut zero = [0; 25];
        keccak256::keccak_f(&mut zero);
        zero
    });
    *ZERO
}

pub fn bind_output(ps: &mut ProverState, outputs: &[State]) -> donor::OutputClaim {
    let _span = tracing::info_span!("Output claim").entered();
    let bits = instance_vars(outputs.len());
    ps.grind(verifier::grinding_bits(bits as u128));
    let instance = ps.sample_vec(bits);
    let mut eq = vec![F128::ZERO; outputs.len().next_power_of_two()];
    let weights = crate::kernels::eq_prefix(&instance, outputs.len(), &mut eq);
    let padding = F128::ONE + weights.iter().copied().sum::<F128>();
    let mut lanes = [F128Unreduced::ZERO; 25];
    for (state, &weight) in outputs.iter().zip(weights) {
        for (acc, &word) in lanes.iter_mut().zip(state) {
            *acc ^= weight.mul_base_unreduced(F64(word));
        }
    }
    let zero = zero_output();
    let lanes =
        std::array::from_fn(|lane| lanes[lane].reduce() + padding.mul_base(F64(zero[lane])));
    ps.add_scalars(&lanes);
    donor::OutputClaim { instance, lanes }
}

pub struct Claim {
    pub value: F128,
    pub mu: [F128; 16],
    /// Seven pack-position coordinates, then instance coordinates.
    pub point: Vec<F128>,
}

pub fn first_flat(ps: &mut ProverState, n: usize, output: &donor::OutputClaim) -> Claim {
    use primitives::multilinear::eq_table;
    ps.grind(verifier::grinding_bits(5));
    let lane = ps.sample_vec(5);
    let lane_weights = eq_table(&lane);
    let mass = prefix_weight(&output.instance, n);
    let pad = F128::ONE + mass;
    let zero = zero_output();
    let value = (0..25)
        .map(|j| lane_weights[j] * (output.lanes[j] + pad.mul_base(F64(zero[j]))))
        .sum::<F128>();
    let constants = [F128::from(F64(1 << 16)), F128::from(F64(1 << 32))];
    let scale = constants.iter().map(|&x| F128::ONE + x).product::<F128>();
    let mut point = constants.map(|x| x * (F128::ONE + x).inv()).to_vec();
    point.extend(lane);
    point.extend(&output.instance);
    Claim {
        value: value * scale.inv(),
        mu: std::array::from_fn(|a| F128::from(F64(1 << a))),
        point,
    }
}

pub fn prefix_weight(point: &[F128], n: usize) -> F128 {
    if n >= 1usize << point.len() {
        return F128::ONE;
    }
    let (mut same, mut total) = (F128::ONE, F128::ZERO);
    for (b, &r) in point.iter().enumerate().rev() {
        if n >> b & 1 != 0 {
            total += same * (F128::ONE + r);
            same *= r;
        } else {
            same *= F128::ONE + r;
        }
    }
    total
}

pub fn iota_weight(mu: &[F128; 16], point: &[F128], n: usize, round: usize) -> F128 {
    let head = primitives::multilinear::eq_table(&point[..7]);
    let mut sum = F128::ZERO;
    let mut bits = keccak256::RC[round];
    while bits != 0 {
        let j = bits.trailing_zeros() as usize;
        sum += mu[j % 16] * head[j / 16];
        bits &= bits - 1;
    }
    sum * prefix_weight(&point[7..], n)
}
