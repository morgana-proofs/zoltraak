//! Upstream Flock's compact Keccak relation: input/output, constant and chi
//! products are committed; all intermediate states remain implicit.
use crate::description::{Component, LocalRelation};
use flock_core::keccak::Z_CONST;
#[cfg(feature = "prover")]
use flock_core::keccak::{ROUND_CONSTANTS, T_PACKED_BIT_BASE};
pub(crate) const WORDS: usize = 671;
pub(crate) const PARAMETERS: [usize; 20] = [
    25, 26, 27, 28, 29, 30, 31, 57, 58, 59, 60, 61, 62, 63, 665, 666, 667, 668, 669, 670,
];
pub(crate) const MODE: usize = Z_CONST + 1;

/// The common circuit stores an input difference Y. Its actual Keccak input
/// is Y + the short-message formatter applied to the parameter words. Mode 0
/// enforces Y = 0; mode 1 permits arbitrary full-state inputs. Both modes use
/// the same A/B maps, so short and full permutations still share a Flock batch.
pub(crate) fn input_sources() -> &'static [crate::description::WordSource] {
    use crate::description::{AffineBit, WordSource};
    static INPUT: std::sync::OnceLock<Vec<WordSource>> = std::sync::OnceLock::new();
    INPUT.get_or_init(|| {
        let p = |word: usize, bit: usize| AffineBit::wire((64 * PARAMETERS[word] + bit) as u32);
        (0..25)
            .map(|lane| {
                WordSource::Affine(
                    (0..64)
                        .map(|bit| {
                            let mut v = AffineBit::wire((64 * lane + bit) as u32);
                            if let Some(i) =
                                [0, 1, 2, 4, 5, 6, 7, 8, 9].iter().position(|&l| l == lane)
                            {
                                if lane != 2 {
                                    v = v.xor(p(i, bit));
                                }
                            }
                            if lane == 2 {
                                if bit < 37 {
                                    v = v.xor(p(2, bit));
                                }
                                if (55..63).contains(&bit) {
                                    v = v.xor(p(2, bit - 18));
                                }
                            }
                            if lane == 6 && bit < 6 {
                                v = v.xor(p(2, 45 + bit));
                            }
                            if lane == 10 && bit == 0 {
                                v = v.xor(p(2, 51));
                            }
                            if lane == 16 && bit == 63 {
                                // A raw permutation (mode=pin=1, parameters=0) keeps the
                                // upstream input representation unchanged.
                                v = v
                                    .xor(AffineBit::wire(Z_CONST as u32))
                                    .xor(AffineBit::wire(MODE as u32));
                            }
                            v
                        })
                        .collect(),
                )
            })
            .collect()
    })
}

#[cfg(feature = "prover")]
fn input_offset(parameters: &[u64], pin: u64, mode: u64) -> [u64; 25] {
    let p = |i| parameters.get(i).copied().unwrap_or(0);
    let mut out = [0; 25];
    for (i, lane) in [0, 1, 2, 4, 5, 6, 7, 8, 9].into_iter().enumerate() {
        if lane != 2 {
            out[lane] = p(i);
        }
    }
    out[2] = (p(2) & ((1 << 37) - 1)) ^ ((p(2) & (((1 << 8) - 1) << 37)) << 18);
    out[6] ^= (p(2) >> 45) & 63;
    out[10] = (p(2) >> 51) & 1;
    out[16] = (pin ^ mode) << 63;
    out
}

pub(crate) struct Circuit;
impl flock_core::lincheck::LincheckCircuit for Circuit {
    fn n_cols(&self) -> usize {
        flock_core::keccak::K
    }
    fn const_pin_col(&self) -> Option<usize> {
        Some(Z_CONST)
    }
    fn fold_alpha_batched(
        &self,
        alpha: flock_core::field::F128,
        weights: &[flock_core::field::F128],
    ) -> Vec<flock_core::field::F128> {
        let mut out = flock_core::keccak::KeccakLincheckCircuit.fold_alpha_batched(alpha, weights);
        let mut pin = flock_core::field::F128::ZERO;
        for &word in &PARAMETERS {
            for bit in 0..64 {
                let row = 64 * word + bit;
                out[row] += alpha * weights[row];
                pin += weights[row];
            }
        }
        let mut input_b = flock_core::field::F128::ZERO;
        for (lane, source) in input_sources().iter().enumerate() {
            let crate::description::WordSource::Affine(rows) = source else {
                unreachable!()
            };
            for (bit, row) in rows.iter().enumerate() {
                let index = 64 * lane + bit;
                // The upstream input self-loop is Y*pin=Y. Replace its B
                // operand by mode and substitute the formatter only into
                // Keccak's recurrence, excluding that self-loop's A operand.
                let coefficient = out[index] + alpha * weights[index];
                for &term in row.terms.iter().skip(1) {
                    out[term as usize] += coefficient;
                }
                input_b += weights[index];
            }
        }
        out[Z_CONST] += input_b + weights[MODE];
        out[MODE] += input_b + alpha * weights[MODE];
        out[Z_CONST] += pin;
        out
    }
}

pub(super) fn compile() -> &'static Component {
    static COMPONENT: std::sync::OnceLock<Component> = std::sync::OnceLock::new();
    COMPONENT.get_or_init(|| Component {
        relation: LocalRelation::KeccakF1600,
        witness_words: WORDS as u32,
        initial: Vec::new(),
        layers: Vec::new(),
        residual: Vec::new(),
        left: Vec::new(),
        right: Vec::new(),
    })
}

#[cfg(feature = "prover")]
fn phi(state: &[u64; 25]) -> [u64; 25] {
    let columns: [u64; 5] = std::array::from_fn(|x| {
        state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20]
    });
    let delta: [u64; 5] =
        std::array::from_fn(|x| columns[(x + 4) % 5] ^ columns[(x + 1) % 5].rotate_left(1));
    let mut mapped = [0; 25];
    for lane in 0..25 {
        mapped[keccak256::PI[lane]] =
            (state[lane] ^ delta[lane % 5]).rotate_left(keccak256::RHO[lane] as u32);
    }
    mapped
}

/// Apply the native linear A/B maps even to a corrupted or custom witness.
/// Intermediate states depend on the *supplied* chi products, not on a fresh
/// valid permutation, so this is the actual linear relation checked by Flock.
#[cfg(feature = "prover")]
pub(crate) fn operands(words: &[u64]) -> [Vec<u64>; 2] {
    assert_eq!(words.len(), WORDS);
    let pin = words[Z_CONST / 64] & 1;
    let mode = (words[MODE / 64] >> (MODE % 64)) & 1;
    let ones = 0u64.wrapping_sub(pin);
    let mut a = vec![0; words.len()];
    let mut b = vec![0; words.len()];
    a[Z_CONST / 64] = pin | (mode << 1);
    b[Z_CONST / 64] = pin | (pin << 1);
    a[..25].copy_from_slice(&words[..25]);
    b[..25].fill(0u64.wrapping_sub(mode));
    let parameters = PARAMETERS.map(|w| words[w]);
    let offset = input_offset(&parameters, pin, mode);
    let mut state: [u64; 25] = std::array::from_fn(|i| words[i] ^ offset[i]);
    for (round, &rc) in ROUND_CONSTANTS.iter().enumerate() {
        let mapped = phi(&state);
        for lane in 0..25 {
            let row = lane / 5 * 5;
            let pos = T_PACKED_BIT_BASE / 64 + round * 25 + lane;
            a[pos] = mapped[row + (lane + 1) % 5] ^ ones;
            b[pos] = mapped[row + (lane + 2) % 5];
            state[lane] = mapped[lane] ^ words[pos];
        }
        state[0] ^= rc & ones;
    }
    a[32..57].copy_from_slice(&state);
    b[32..57].fill(ones);
    for &w in &PARAMETERS {
        a[w] = words[w];
        b[w] = ones;
    }
    [a, b]
}

#[cfg(feature = "prover")]
pub(super) fn witness(arguments: &[u64]) -> crate::prover::witness::DenseWitness {
    assert_eq!(arguments.len(), 50);
    witness_parameters(arguments[25..].try_into().unwrap(), &arguments[..25], &[])
}
#[cfg(feature = "prover")]
pub(crate) fn witness_parameters(
    input: &[u64; 25],
    output: &[u64],
    parameters: &[u64],
) -> crate::prover::witness::DenseWitness {
    witness_mode(input, output, parameters, 1)
}

#[cfg(all(feature = "prover", test))]
pub(crate) fn witness_short(
    output: &[u64],
    parameters: &[u64],
) -> crate::prover::witness::DenseWitness {
    let input = input_offset(parameters, 1, 0);
    witness_mode(&input, output, parameters, 0)
}

#[cfg(feature = "prover")]
fn witness_mode(
    input: &[u64; 25],
    output: &[u64],
    parameters: &[u64],
    mode: u64,
) -> crate::prover::witness::DenseWitness {
    let mut words = vec![0; WORDS];
    let aux = write_mode(input, output, parameters, mode, |start, values: &[u64]| {
        words[start..start + values.len()].copy_from_slice(values)
    });
    crate::prover::witness::DenseWitness::completed(words, aux)
}

/// Generate a short trace directly into an word sink, writing every word.
#[cfg(feature = "prover")]
pub(crate) fn write_short(
    output: &[u64],
    parameters: &[u64],
    emit: impl FnMut(usize, &[u64]),
) -> crate::compiler::WitnessAux {
    let input = input_offset(parameters, 1, 0);
    write_mode(&input, output, parameters, 0, emit)
}

/// Generate a full trace directly into an word sink, writing every word.
#[cfg(feature = "prover")]
pub(crate) fn write_parameters(
    input: &[u64; 25],
    output: &[u64],
    parameters: &[u64],
    emit: impl FnMut(usize, &[u64]),
) -> crate::compiler::WitnessAux {
    write_mode(input, output, parameters, 1, emit)
}

#[cfg(feature = "prover")]
fn write_mode(
    input: &[u64; 25],
    output: &[u64],
    parameters: &[u64],
    mode: u64,
    mut emit: impl FnMut(usize, &[u64]),
) -> crate::compiler::WitnessAux {
    assert!(output.len() <= 25 && parameters.len() <= PARAMETERS.len());
    let (mut a, mut b) = (vec![0; WORDS], vec![0; WORDS]);
    let mut all_parameters = [0u64; 20];
    all_parameters[..parameters.len()].copy_from_slice(parameters);
    for (start, end, base) in [(0, 7, 25), (7, 14, 57), (14, 20, 665)] {
        emit(base, &all_parameters[start..end]);
    }
    let offset = input_offset(parameters, 1, mode);
    for i in 0..25 {
        a[i] = input[i] ^ offset[i];
    }
    emit(0, &a[..25]);
    emit(Z_CONST / 64, &[1 | (mode << 1)]);
    a[Z_CONST / 64] = 1 | (mode << 1);
    b[Z_CONST / 64] = 3;
    b[..25].fill(0u64.wrapping_sub(mode));
    let mut state = *input;
    for (round, &rc) in ROUND_CONSTANTS.iter().enumerate() {
        let mapped = phi(&state);
        let mut products = [0; 25];
        for lane in 0..25 {
            let row = lane / 5 * 5;
            let pos = T_PACKED_BIT_BASE / 64 + round * 25 + lane;
            a[pos] = !mapped[row + (lane + 1) % 5];
            b[pos] = mapped[row + (lane + 2) % 5];
            let product = a[pos] & b[pos];
            products[lane] = product;
            state[lane] = mapped[lane] ^ product;
        }
        emit(T_PACKED_BIT_BASE / 64 + round * 25, &products);
        state[0] ^= rc;
    }
    let mut public_output = state;
    public_output[..output.len()].copy_from_slice(output);
    emit(32, &public_output);
    for (i, &word) in PARAMETERS.iter().enumerate() {
        a[word] = parameters.get(i).copied().unwrap_or(0);
        b[word] = u64::MAX;
    }
    a[32..57].copy_from_slice(&state);
    b[32..57].fill(u64::MAX);
    crate::compiler::WitnessAux {
        operands: Some([a, b]),
    }
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use crate::prover::ComponentWitness;
    use flock_core::{field::F128, lincheck::LincheckCircuit};

    #[test]
    fn native_writer_initializes_each_word_exactly_once() {
        for n in [0, 9, 20] {
            let parameters = (0..n)
                .map(|i| (i as u64 + 3).wrapping_mul(0x9e3779b97f4a7c15))
                .collect::<Vec<_>>();
            for full in [false, true] {
                let input = if full {
                    std::array::from_fn(|i| (i as u64 + 7).wrapping_mul(0x123456789abcdef))
                } else {
                    input_offset(&parameters, 1, 0)
                };
                let mut output = input;
                keccak256::keccak_f(&mut output);
                let mut words = [0; WORDS];
                let mut writes = [0; WORDS];
                let emit = |start: usize, values: &[u64]| {
                    words[start..start + values.len()].copy_from_slice(values);
                    for count in &mut writes[start..start + values.len()] {
                        *count += 1;
                    }
                };
                let aux = if full {
                    write_parameters(&input, &output, &parameters, emit)
                } else {
                    write_short(&output[..2], &parameters, emit)
                };
                assert!(writes.iter().all(|&n| n == 1));
                assert_eq!(aux.operands.unwrap(), operands(&words));
            }
        }
    }

    #[test]
    fn short_format_is_local_and_full_inputs_use_the_identical_linear_maps() {
        let parameters = (0..20)
            .map(|i| (i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15))
            .collect::<Vec<_>>();
        let input = input_offset(&parameters, 1, 0);
        let mut output = input;
        keccak256::keccak_f(&mut output);
        let short = witness_short(&output[..2], &parameters[..9]);
        let full = witness_parameters(&input, &output, &parameters);
        for w in [&short, &full] {
            let words = w.words().iter().map(|v| v.0).collect::<Vec<_>>();
            assert_eq!(
                std::array::from_fn::<_, 25, _>(|i| input_sources()[i].evaluate(&words)),
                input
            );
            let ab = operands(&words);
            assert_eq!(
                w.check_operands().unwrap(),
                ab.each_ref().map(|v| v.as_slice())
            );
            for i in 0..WORDS {
                assert_eq!(ab[0][i] & ab[1][i], words[i]);
            }
        }
        assert!(short.words()[..25].iter().all(|v| v.0 == 0));
        // An arbitrary input remains a valid full permutation, but switching
        // it to short mode must fail even if its entire Keccak trace is valid.
        let arbitrary = [u64::MAX; 25];
        let mut arbitrary_output = arbitrary;
        keccak256::keccak_f(&mut arbitrary_output);
        let full = witness_parameters(&arbitrary, &arbitrary_output, &parameters);
        let mut words = full.words().iter().map(|v| v.0).collect::<Vec<_>>();
        words[MODE / 64] ^= 1 << (MODE % 64);
        let ab = operands(&words);
        assert!((0..25).any(|i| ab[0][i] & ab[1][i] != words[i]));
    }

    #[test]
    fn compact_lane_witness_matches_native_keccak_and_all_retained_operands() {
        for input in [
            [0; 25],
            [u64::MAX; 25],
            std::array::from_fn(|i| (i as u64).wrapping_mul(0x9e3779b97f4a7c15)),
        ] {
            let mut output = input;
            keccak256::keccak_f(&mut output);
            let w = witness(&output.into_iter().chain(input).collect::<Vec<_>>());
            assert_eq!(w.words().len(), WORDS);
            let words = w.words().iter().map(|v| v.0).collect::<Vec<_>>();
            let ab = w.check_operands().unwrap();
            assert_eq!(operands(&words), ab.map(|v| v.to_vec()));
            for i in 0..words.len() {
                assert_eq!(ab[0][i] & ab[1][i], words[i], "row word {i}");
            }
            assert_eq!(&words[..25], &input);
            assert_eq!(&words[32..57], &output);
        }
    }

    #[test]
    fn compact_operand_maps_are_the_exact_upstream_walker_on_arbitrary_witnesses() {
        let mut seed = 0x5ac7_1234_fead_1247u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let eq = (0..flock_core::keccak::K)
            .map(|_| F128::new(next(), next()))
            .collect::<Vec<_>>();
        let alpha = F128::new(next(), next());
        let comb = Circuit.fold_alpha_batched(alpha, &eq);
        for pin in [0, 1, u64::MAX] {
            let mut words = (0..WORDS).map(|_| next()).collect::<Vec<_>>();
            words[Z_CONST / 64] = pin;
            let [a, b] = operands(&words);
            let mut expected = F128::ZERO;
            let mut actual = F128::ZERO;
            for (i, &word) in words.iter().enumerate() {
                for bit in 0..64 {
                    if a[i] >> bit & 1 != 0 {
                        expected += alpha * eq[64 * i + bit];
                    }
                    if b[i] >> bit & 1 != 0 {
                        expected += eq[64 * i + bit];
                    }
                    if word >> bit & 1 != 0 {
                        actual += comb[64 * i + bit];
                    }
                }
            }
            assert_eq!(actual, expected, "pin {pin}");
        }
    }
}
