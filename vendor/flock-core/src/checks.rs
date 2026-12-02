//! Boolean union checks without commitment, wiring, ring switch, or PCS.
//!
//! Extracted from flock-prover's `prove_union_with_binding_zerocheck`.
//! The caller must first bind the full circuit relations, declared counts,
//! and witness commitment into its challenger. This module owns packing and
//! the union zerocheck/lincheck pair, returning two claims on the virtual
//! BatchMajor union witness (undeclared rows and padding are zero).

use crate::{
    challenger::Challenger,
    field::F128,
    lincheck::{self, LincheckCircuit, LincheckGrinding, UnionLincheckSlot},
    proof::{BooleanPiopProof, ZClaim},
    r1cs::SparseBinaryMatrix,
    schedule::{Registry, Slot, TableClass, TableType},
    union::UnionInstance,
    zerocheck::{self, ZerocheckGrinding},
};
use rayon::prelude::*;
use std::cmp::Reverse;

#[derive(Clone, Copy, Debug)]
pub struct Shape {
    pub bits: usize,
    pub constant: usize,
}

/// Program geometry and the count-dependent uniform-capacity union layout.
/// Relations themselves are borrowed as LincheckCircuit implementations.
pub struct Layout {
    registry: Registry,
    counts: Vec<usize>,
    order: Vec<usize>,
}

impl Layout {
    pub fn new(shapes: &[Shape], counts: &[usize]) -> Result<Self, &'static str> {
        if shapes.is_empty() || shapes.len() != counts.len() {
            return Err("Flock checks shapes/counts");
        }
        let mut order = (0..shapes.len()).collect::<Vec<_>>();
        if shapes.iter().any(|s| {
            s.bits == 0
                || !s.bits.is_multiple_of(64)
                || s.constant >= s.bits
                || s.bits > 1usize << 40
        }) {
            return Err("Flock checks shape");
        }
        order.sort_by_key(|&i| Reverse(shapes[i].bits.next_power_of_two().max(128)));
        // A whole BatchMajor word column covers a round-one window at nu>=6.
        // This also guarantees the zerocheck's minimum 13-variable domain.
        let nu = counts
            .iter()
            .copied()
            .max()
            .unwrap()
            .max(1)
            .checked_next_power_of_two()
            .ok_or("Flock checks capacity")?
            .ilog2() as usize;
        let nu = nu.max(6);
        let total = shapes
            .iter()
            .try_fold(0usize, |sum, s| {
                sum.checked_add(s.bits.next_power_of_two().max(128))
            })
            .ok_or("Flock checks size")?;
        let capacity = 1usize
            .checked_shl(nu as u32)
            .ok_or("Flock checks capacity")?;
        if total
            .checked_next_power_of_two()
            .and_then(|n| n.checked_mul(capacity))
            .is_none()
        {
            return Err("Flock checks size");
        }
        let types = order
            .iter()
            .map(|&i| {
                let s = shapes[i];
                // Shape-only registry entries are the existing walker convention.
                // No matrix is materialized or used as a relation commitment.
                let geometry_only = || SparseBinaryMatrix::new(0, 0, Vec::new());
                TableType {
                    k_log: s.bits.next_power_of_two().max(128).ilog2() as usize,
                    useful_bits: s.bits,
                    a_0: geometry_only(),
                    b_0: geometry_only(),
                    c_0: geometry_only(),
                    const_pin: Some(s.constant),
                    class: TableClass::Boolean,
                    io_schema: Vec::new(),
                    zeroed_word_cols: Vec::new(),
                }
            })
            .collect();
        Ok(Self {
            registry: Registry::new(types, nu),
            counts: order.iter().map(|&i| counts[i]).collect(),
            order,
        })
    }

    fn union(&self) -> UnionInstance<'_> {
        UnionInstance::new(&self.registry, self.counts.clone())
    }
    pub fn m(&self) -> usize {
        self.registry.m_total()
    }
    pub fn instance_log(&self) -> usize {
        self.registry.nu()
    }
    /// Component index and its slot in the virtual union's address space.
    pub fn slots(&self) -> impl Iterator<Item = (usize, &Slot)> {
        self.order.iter().copied().zip(self.registry.slots())
    }
    pub fn proof_limit(&self) -> u64 {
        4096 + 1024 * (self.m() + self.order.len()) as u64
    }

    fn bind<Ch: Challenger>(&self, challenger: &mut Ch) {
        challenger.observe_label(b"flock-boolean-checks-v1");
        challenger.observe_f128(F128::new(
            self.order.len() as u64,
            self.instance_log() as u64,
        ));
        for ((&index, ty), &count) in self
            .order
            .iter()
            .zip(self.registry.types())
            .zip(&self.counts)
        {
            challenger.observe_f128(F128::new(index as u64, count as u64));
            challenger.observe_f128(F128::new(
                ty.useful_bits as u64,
                ty.const_pin.unwrap() as u64,
            ));
        }
    }
}

/// Borrowed logical words, optionally mapped into immutable packed storage.
#[derive(Clone, Copy)]
pub enum WordSlice<'a> {
    Dense(&'a [u64]),
    Indexed {
        data: &'a [u64],
        columns: &'a [(usize, usize)],
        row: usize,
    },
}
impl<'a> WordSlice<'a> {
    pub fn len(&self) -> usize {
        match self {
            Self::Dense(v) => v.len(),
            Self::Indexed { columns, .. } => columns.len(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn get(&self, i: usize) -> Option<&u64> {
        (i < self.len()).then(|| &self[i])
    }
    pub fn iter(&self) -> impl Iterator<Item = &u64> {
        (0..self.len()).map(|i| &self[i])
    }
}
impl<'a> From<&'a [u64]> for WordSlice<'a> {
    fn from(v: &'a [u64]) -> Self {
        Self::Dense(v)
    }
}
impl std::ops::Index<usize> for WordSlice<'_> {
    type Output = u64;
    fn index(&self, i: usize) -> &u64 {
        match self {
            Self::Dense(v) => &v[i],
            Self::Indexed { data, columns, row } => {
                let (offset, stride) = columns[i];
                &data[offset + row * stride]
            }
        }
    }
}
/// One generated row: bit-packed witness and retained A*w/B*w operands.
pub struct Row<'a> {
    pub z: WordSlice<'a>,
    pub a: &'a [u64],
    pub b: &'a [u64],
}
pub struct Input<'a> {
    pub rows: &'a [Row<'a>],
    pub circuit: &'a dyn LincheckCircuit,
}
pub type Transpose = fn(&[u8; 64], &mut [u8; 64]);

fn default_transpose(input: &[u8; 64], output: &mut [u8; 64]) {
    let words =
        std::array::from_fn(|i| u64::from_le_bytes(input[8 * i..8 * i + 8].try_into().unwrap()));
    crate::bits::transpose_8_u64s_to_64_bytes(&words, output);
}

/// Prove all slots together using Flock's standard bit transpose.
pub fn prove<Ch: Challenger>(
    layout: &Layout,
    inputs: &[Input<'_>],
    challenger: &mut Ch,
) -> Result<(BooleanPiopProof, [ZClaim; 2]), &'static str> {
    prove_with_transpose(layout, inputs, default_transpose, challenger)
}

/// Same PIOP, with a caller-supplied equivalent transpose kernel.
/// `output[8*b+t] bit r = input[8*r+b] bit t`.
pub fn prove_with_transpose<Ch: Challenger>(
    layout: &Layout,
    inputs: &[Input<'_>],
    transpose: Transpose,
    challenger: &mut Ch,
) -> Result<(BooleanPiopProof, [ZClaim; 2]), &'static str> {
    prove_with_transpose_and_stripes(layout, inputs, transpose, challenger)
        .map(|(proof, claims, _)| (proof, claims))
}

/// Also retain the exact zero-padded bit stripes consumed by lincheck.
/// Callers can reuse this representation for subsequent witness reductions.
pub fn prove_with_transpose_and_stripes<Ch: Challenger>(
    layout: &Layout,
    inputs: &[Input<'_>],
    transpose: Transpose,
    challenger: &mut Ch,
) -> Result<(BooleanPiopProof, [ZClaim; 2], Vec<Vec<u8>>), &'static str> {
    if inputs.len() != layout.order.len() {
        return Err("Flock checks inputs");
    }
    for ((&index, ty), &count) in layout
        .order
        .iter()
        .zip(layout.registry.types())
        .zip(&layout.counts)
    {
        let input = &inputs[index];
        if input.rows.len() != count
            || input.circuit.n_cols() != 1 << ty.k_log
            || input.circuit.const_pin_col() != ty.const_pin
        {
            return Err("Flock checks input geometry");
        }
        if input.rows.iter().any(|r| {
            [r.z.len(), r.a.len(), r.b.len()]
                .into_iter()
                .any(|n| n != ty.useful_bits / 64)
        }) {
            return Err("Flock checks row length");
        }
    }
    let packing = tracing::info_span!("Flock packing").entered();
    let union = layout.union();
    let capacity = 1 << layout.instance_log();
    let mut z = vec![F128::ZERO; union.packed_len()];
    let mut a = vec![F128::ZERO; union.packed_len()];
    let mut b = vec![F128::ZERO; union.packed_len()];
    let dests = union.slot_dests(&mut z, &mut a, &mut b, true, false);
    let stripes = dests
        .into_par_iter()
        .enumerate()
        .map(|(slot, dst)| {
            let ty = &layout.registry.types()[slot];
            let input = &inputs[layout.order[slot]];
            for (instance, row) in input.rows.iter().enumerate() {
                for word in 0..row.z.len() {
                    let index = (word / 2) * capacity + instance;
                    for (buf, value) in [
                        (&mut *dst.z, row.z[word]),
                        (&mut *dst.a, row.a[word]),
                        (&mut *dst.b, row.b[word]),
                    ] {
                        if word % 2 == 0 {
                            buf[index].lo = value;
                        } else {
                            buf[index].hi = value;
                        }
                    }
                }
            }
            let k = 1 << ty.k_log;
            let mut stripe = vec![0; capacity * k / 8];
            for group in 0..input.rows.len().div_ceil(8) {
                for word in 0..ty.useful_bits / 64 {
                    let bytes = std::array::from_fn(|i| {
                        input
                            .rows
                            .get(8 * group + i / 8)
                            .map_or(0, |r| r.z[word].to_le_bytes()[i % 8])
                    });
                    let out: &mut [u8; 64] = (&mut stripe
                        [group * k + 64 * word..group * k + 64 * word + 64])
                        .try_into()
                        .unwrap();
                    transpose(&bytes, out);
                }
            }
            stripe
        })
        .collect::<Vec<_>>();
    drop(packing);
    let circuits = inputs.iter().map(|i| i.circuit).collect::<Vec<_>>();
    prove_prepared(layout, &circuits, z, a, b, stripes, challenger)
}

pub(super) fn prove_prepared<Ch: Challenger>(
    layout: &Layout,
    circuits: &[&dyn LincheckCircuit],
    z: Vec<F128>,
    a: Vec<F128>,
    b: Vec<F128>,
    stripes: Vec<Vec<u8>>,
    challenger: &mut Ch,
) -> Result<(BooleanPiopProof, [ZClaim; 2], Vec<Vec<u8>>), &'static str> {
    prove_prepared_inner(layout, circuits, z, a, b, stripes, false, challenger)
        .map(|(p, c, s, _)| (p, c, s))
}
pub(super) fn prove_prepared_capture<Ch: Challenger>(
    layout: &Layout,
    circuits: &[&dyn LincheckCircuit],
    z: Vec<F128>,
    a: Vec<F128>,
    b: Vec<F128>,
    stripes: Vec<Vec<u8>>,
    challenger: &mut Ch,
) -> Result<(BooleanPiopProof, [ZClaim; 2], Vec<Vec<u8>>, [[F128; 64]; 2]), &'static str> {
    prove_prepared_inner(layout, circuits, z, a, b, stripes, true, challenger)
        .map(|(p, c, s, v)| (p, c, s, v.expect("captured slices")))
}
fn prove_prepared_inner<Ch: Challenger>(
    layout: &Layout,
    circuits: &[&dyn LincheckCircuit],
    z: Vec<F128>,
    a: Vec<F128>,
    b: Vec<F128>,
    stripes: Vec<Vec<u8>>,
    capture: bool,
    challenger: &mut Ch,
) -> Result<
    (
        BooleanPiopProof,
        [ZClaim; 2],
        Vec<Vec<u8>>,
        Option<[[F128; 64]; 2]>,
    ),
    &'static str,
> {
    let union = layout.union();
    assert_eq!(z.len(), union.packed_len());
    assert_eq!(a.len(), z.len());
    assert_eq!(b.len(), z.len());
    assert_eq!(stripes.len(), layout.order.len());
    layout.bind(challenger);
    // The caller's commitment authenticates the virtual zero padding too.
    // These byte views are LE by the F128 representation and target ABI.
    let bytes = |v: &[F128]| -> &[u8] {
        // SAFETY: F128 is repr(C), two u64 limbs; byte reads are valid.
        unsafe { std::slice::from_raw_parts(v.as_ptr().cast(), std::mem::size_of_val(v)) }
    };
    let (zerocheck, zero, c_slices) = tracing::info_span!("Flock zerocheck").in_scope(|| {
        if capture {
            let (p, c, s) = zerocheck::prove_packed_padded_capture_s_hat_v_c_with_grinding(
                bytes(&a),
                bytes(&b),
                bytes(&z),
                union.m_bool(),
                &union.boolean_padding_spec(),
                ZerocheckGrinding::per_challenge_128(),
                challenger,
            );
            (p, c, Some(s))
        } else {
            let (p, c) = zerocheck::prove_packed_padded_with_grinding(
                bytes(&a),
                bytes(&b),
                bytes(&z),
                union.m_bool(),
                &union.boolean_padding_spec(),
                ZerocheckGrinding::per_challenge_128(),
                challenger,
            );
            (p, c, None)
        }
    });
    let x_ab =
        union.x_ab_from_multilinear_values(lincheck::SkipPoint::Phi8(zero.z), &zero.mlv_challenges);
    let slots = stripes
        .iter()
        .enumerate()
        .map(|(i, stripe)| UnionLincheckSlot {
            z_lincheck: stripe,
            circuit: circuits[layout.order[i]],
        })
        .collect::<Vec<_>>();
    let (lincheck, linear, row_fold) = tracing::info_span!("Flock lincheck").in_scope(|| {
        lincheck::prove_union_capture_z_vec_with_grinding(
            &union,
            &slots,
            &x_ab,
            LincheckGrinding::per_challenge_128(),
            challenger,
        )
    });
    let claims = [
        ZClaim {
            point: union.ab_claim_point(linear.r_inner_skip, &linear.r_inner_rest, &x_ab.x_outer),
            value: linear.w,
        },
        ZClaim {
            point: union.c_claim_point(lincheck::SkipPoint::Phi8(zero.z), &zero.r_rest),
            value: zero.c_eval,
        },
    ];
    let slices = c_slices.map(|c| {
        let _span = tracing::info_span!("Flock captured slices").entered();
        assert_eq!(c.len(), 128);
        let bit6 = claims[1].point.x_inner_rest[0];
        let c = std::array::from_fn(|b| c[b] + bit6 * (c[b] + c[64 + b]));
        let p = &claims[0].point;
        let point = p
            .x_inner_rest
            .iter()
            .chain(&p.x_outer[layout.instance_log()..])
            .copied()
            .collect::<Vec<_>>();
        let word = lincheck::build_eq_table(&point);
        assert_eq!(row_fold.len(), 64 * word.len());
        let mut ab = [F128::ZERO; 64];
        for (row, &weight) in row_fold.chunks_exact(64).zip(&word) {
            add_scaled_slice(&mut ab, row, weight);
        }
        [ab, c]
    });
    Ok((
        BooleanPiopProof {
            zerocheck,
            lincheck,
        },
        claims,
        stripes,
        slices,
    ))
}

fn add_scaled_slice(out: &mut [F128], values: &[F128], scale: F128) {
    assert_eq!(out.len(), values.len());
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq"
    ))]
    {
        use core::arch::x86_64::*;
        use flock_field::gf2_128::x86_64::ghash_mul_x4;
        let r = unsafe {
            _mm512_set_epi64(
                scale.hi as i64,
                scale.lo as i64,
                scale.hi as i64,
                scale.lo as i64,
                scale.hi as i64,
                scale.lo as i64,
                scale.hi as i64,
                scale.lo as i64,
            )
        };
        let n = out.len() / 4 * 4;
        for i in (0..n).step_by(4) {
            unsafe {
                let a = _mm512_loadu_si512(out.as_ptr().add(i).cast());
                let b = _mm512_loadu_si512(values.as_ptr().add(i).cast());
                _mm512_storeu_si512(
                    out.as_mut_ptr().add(i).cast(),
                    _mm512_xor_si512(a, ghash_mul_x4(b, r)),
                );
            }
        }
        for i in n..out.len() {
            out[i] += scale * values[i];
        }
        return;
    }
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq"
    )))]
    for (o, &v) in out.iter_mut().zip(values) {
        *o += scale * v;
    }
}

/// Verify both union PIOPs and discharge their actual circuit assertion.
/// The two returned claims must still be authenticated by the caller's PCS.
pub fn verify<Ch: Challenger>(
    layout: &Layout,
    circuits: &[&dyn LincheckCircuit],
    proof: &BooleanPiopProof,
    challenger: &mut Ch,
) -> Result<[ZClaim; 2], &'static str> {
    if circuits.len() != layout.order.len() {
        return Err("Flock checks circuits");
    }
    layout.bind(challenger);
    let union = layout.union();
    let zero = zerocheck::verify_with_grinding(
        union.m_bool(),
        &proof.zerocheck,
        ZerocheckGrinding::per_challenge_128(),
        challenger,
    )
    .map_err(|_| "Flock union zerocheck")?;
    let x_ab =
        union.x_ab_from_multilinear_values(lincheck::SkipPoint::Phi8(zero.z), &zero.mlv_challenges);
    let circuits = layout
        .order
        .iter()
        .map(|&i| circuits[i])
        .collect::<Vec<_>>();
    let linear = lincheck::verify_union_with_grinding(
        &union,
        &circuits,
        &x_ab,
        zero.a_eval,
        zero.b_eval,
        &proof.lincheck,
        LincheckGrinding::per_challenge_128(),
        challenger,
    )
    .map_err(|_| "Flock union lincheck")?;
    Ok([
        ZClaim {
            point: union.ab_claim_point(linear.r_inner_skip, &linear.r_inner_rest, &x_ab.x_outer),
            value: linear.w,
        },
        ZClaim {
            point: union.c_claim_point(lincheck::SkipPoint::Phi8(zero.z), &zero.r_rest),
            value: zero.c_eval,
        },
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::challenger::FsChallenger;

    // Row zero is w[1] & w[2] = w[0]; remaining rows are w[i]*pin=w[i].
    struct Circuit {
        bits: usize,
    }
    impl LincheckCircuit for Circuit {
        fn n_cols(&self) -> usize {
            self.bits.next_power_of_two().max(128)
        }
        fn const_pin_col(&self) -> Option<usize> {
            Some(self.bits - 1)
        }
        fn fold_alpha_batched(&self, alpha: F128, weights: &[F128]) -> Vec<F128> {
            let mut out = vec![F128::ZERO; self.n_cols()];
            out[1] += alpha * weights[0];
            out[2] += weights[0];
            for i in 1..self.bits {
                out[i] += alpha * weights[i];
                out[self.bits - 1] += weights[i];
            }
            out
        }
    }
    struct WrongCircuit<'a>(&'a Circuit);
    impl LincheckCircuit for WrongCircuit<'_> {
        fn n_cols(&self) -> usize {
            self.0.n_cols()
        }
        fn const_pin_col(&self) -> Option<usize> {
            self.0.const_pin_col()
        }
        fn fold_alpha_batched(&self, alpha: F128, weights: &[F128]) -> Vec<F128> {
            let mut out = self.0.fold_alpha_batched(alpha, weights);
            out[3] += alpha * weights[0];
            out
        }
    }

    #[test]
    fn union_checks_return_exactly_two_authentic_claims_and_verify_actual_wiring() {
        let shapes = [64, 320, 128].map(|bits| Shape {
            bits,
            constant: bits - 1,
        });
        let circuits = shapes.map(|s| Circuit { bits: s.bits });
        for counts in [[1, 3, 0], [3, 0, 65], [0, 0, 0]] {
            let layout = Layout::new(&shapes, &counts).unwrap();
            let owned = shapes
                .iter()
                .enumerate()
                .map(|(slot, shape)| {
                    (0..counts[slot])
                        .map(|instance| {
                            let mut z = (0..shape.bits / 64)
                                .map(|word| {
                                    (word as u64 + 17 * instance as u64 + 3)
                                        .wrapping_mul(0x9e3779b97f4a7c15)
                                })
                                .collect::<Vec<_>>();
                            z[shape.constant / 64] |= 1 << (shape.constant % 64);
                            z[0] = (z[0] & !1) | ((z[0] >> 1) & (z[0] >> 2) & 1);
                            let mut a = z.clone();
                            let mut b = vec![u64::MAX; z.len()];
                            a[0] = (a[0] & !1) | ((z[0] >> 1) & 1);
                            b[0] = (b[0] & !1) | ((z[0] >> 2) & 1);
                            [z, a, b]
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let rows = owned
                .iter()
                .map(|rows| {
                    rows.iter()
                        .map(|r| Row {
                            z: r[0].as_slice().into(),
                            a: &r[1],
                            b: &r[2],
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let inputs = rows
                .iter()
                .zip(&circuits)
                .map(|(rows, circuit)| Input { rows, circuit })
                .collect::<Vec<_>>();
            let new_challenger = || FsChallenger::new(b"checks-union-test");
            let (proof, claims) = prove(&layout, &inputs, &mut new_challenger()).unwrap();
            let refs = circuits
                .iter()
                .map(|c| c as &dyn LincheckCircuit)
                .collect::<Vec<_>>();
            assert_eq!(
                verify(&layout, &refs, &proof, &mut new_challenger()).unwrap(),
                claims
            );
            for claim in &claims {
                let bit_weights = claim.point.z_skip.weights(6);
                let suffix = claim
                    .point
                    .x_inner_rest
                    .iter()
                    .chain(&claim.point.x_outer)
                    .copied()
                    .collect::<Vec<_>>();
                let mut expected = F128::ZERO;
                for (component, slot) in layout.slots() {
                    for (instance, row) in rows[component].iter().enumerate() {
                        for (word, &value) in row.z.iter().enumerate() {
                            for bit in 0..64 {
                                if value >> bit & 1 == 0 {
                                    continue;
                                }
                                let address = slot.offset
                                    + ((word / 2) << (7 + layout.instance_log()))
                                    + (instance << 7)
                                    + (word % 2) * 64
                                    + bit;
                                let high =
                                    suffix.iter().enumerate().fold(F128::ONE, |v, (i, &r)| {
                                        v * if (address >> (6 + i)) & 1 == 1 {
                                            r
                                        } else {
                                            F128::ONE + r
                                        }
                                    });
                                expected += bit_weights[address % 64] * high;
                            }
                        }
                    }
                }
                assert_eq!(claim.value, expected);
            }
            let mut bad = proof.clone();
            bad.zerocheck.multilinear_rounds[0].0 += F128::ONE;
            assert!(verify(&layout, &refs, &bad, &mut new_challenger()).is_err());
            if counts[0] > 0 {
                let wrong = WrongCircuit(&circuits[0]);
                let mut wrong_refs = refs.clone();
                wrong_refs[0] = &wrong;
                assert!(verify(&layout, &wrong_refs, &proof, &mut new_challenger()).is_err());
                let mut other_counts = counts;
                other_counts[0] += 1;
                let other_layout = Layout::new(&shapes, &other_counts).unwrap();
                assert!(verify(&other_layout, &refs, &proof, &mut new_challenger()).is_err());
            }
        }
    }
}
