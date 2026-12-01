//! Pack operands retained by witness generation using the master's transpose.

use super::Checks;
use crate::description::{AffineBit, Component};
use crate::prover::{ComponentWitness, gkr::transpose64};
use primitives::field::F64;
use std::borrow::Cow;

pub(super) struct Inputs {
    pub a: Vec<u8>,
    pub b: Vec<u8>,
    pub z: Vec<u8>,
    pub linear: Vec<u8>,
}

// Raw/custom witnesses and mutated DenseWitnesses have no retained operands.
// Evaluate the actual wiring in that case, including an invalid constant pin.
fn operands(component: &Component, checks: &Checks, words: &[F64]) -> [Vec<u64>; 2] {
    let pin = (words[checks.constant / 64].0 >> (checks.constant % 64)) & 1;
    let eval = |row: &AffineBit| {
        row.terms
            .iter()
            .fold(if row.constant { pin } else { 0 }, |v, &i| {
                v ^ ((words[i as usize / 64].0 >> (i % 64)) & 1)
            })
    };
    [&component.layers[0].left, &component.layers[0].right].map(|rows| {
        let mut out = vec![0; words.len()];
        for (i, row) in rows.iter().enumerate() {
            out[i / 64] |= eval(row) << (i % 64);
        }
        out
    })
}

pub(super) fn generate(
    component: &Component,
    checks: &Checks,
    m: usize,
    witnesses: &[Box<dyn ComponentWitness>],
) -> Inputs {
    let _span = tracing::info_span!("Flock packed inputs").entered();
    let inputs = witnesses
        .iter()
        .map(|w| {
            let words = w.words();
            let ab = match w.check_operands() {
                Some(ab) => ab.map(Cow::Borrowed),
                None => operands(component, checks, words).map(Cow::Owned),
            };
            (words, ab)
        })
        .collect::<Vec<_>>();
    let k = 1usize << checks.k_log;
    let n = 1usize << (m - checks.k_log);
    let batches = parallel::map_collect(n.div_ceil(64), |batch| {
        let start = batch * 64;
        let count = (n - start).min(64);
        let mut out = Inputs {
            a: vec![0; count * k / 8],
            b: vec![0; count * k / 8],
            z: vec![0; count * k / 8],
            linear: vec![0; count * k / 8],
        };
        // Padded instances copy row zero, including its retained operands.
        for word in 0..inputs[0].0.len() {
            let mut rows = [0; 64];
            for (i, row) in rows[..count].iter_mut().enumerate() {
                let (words, ab) = inputs.get(start + i).unwrap_or(&inputs[0]);
                *row = words[word].0;
                let offset = i * (k / 8) + word * 8;
                out.z[offset..offset + 8].copy_from_slice(&row.to_le_bytes());
                out.a[offset..offset + 8].copy_from_slice(&ab[0][word].to_le_bytes());
                out.b[offset..offset + 8].copy_from_slice(&ab[1][word].to_le_bytes());
            }
            transpose64(&mut rows);
            for (bit, column) in rows.into_iter().enumerate() {
                for (stripe, value) in column.to_le_bytes()[..count / 8].iter().enumerate() {
                    out.linear[stripe * k + 64 * word + bit] = *value;
                }
            }
        }
        out
    });
    let length = 1 << (m - 3);
    let mut out = Inputs {
        a: Vec::with_capacity(length),
        b: Vec::with_capacity(length),
        z: Vec::with_capacity(length),
        linear: Vec::with_capacity(length),
    };
    for batch in batches {
        out.a.extend(batch.a);
        out.b.extend(batch.b);
        out.z.extend(batch.z);
        out.linear.extend(batch.linear);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::{ComponentBuilder, Word};
    use crate::description::{AffineBit, Component};
    use flock_core::{field::F128, lincheck, r1cs};

    fn compare(component: &Component, counts: &[usize]) {
        let matrices = Checks::new(component).unwrap();
        for &count in counts {
            // Arbitrary rows deliberately include invalid witnesses and pins.
            let rows = (0..count)
                .map(|i| {
                    (0..component.witness_words as usize)
                        .map(|w| {
                            F64((i as u64 * 0x10001 + w as u64 + 1)
                                .wrapping_mul(0x9e3779b97f4a7c15)
                                .rotate_left((i + w) as u32))
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let witnesses = rows
                .iter()
                .map(|row| {
                    Box::new(crate::prover::witness::DenseWitness::new(
                        row.iter().map(|w| w.0).collect(),
                    )) as Box<dyn ComponentWitness>
                })
                .collect::<Vec<_>>();
            let inputs = rows.iter().map(Vec::as_slice).collect::<Vec<_>>();
            let m = matrices.m(count);
            let actual = generate(component, &matrices, m, &witnesses);
            let k = 1usize << matrices.k_log;
            let n = 1usize << (m - matrices.k_log);
            let mut packed = vec![F128::ZERO; 1 << (m - 7)];
            for instance in 0..n {
                let input = inputs.get(instance).unwrap_or(&inputs[0]);
                for (word, value) in input.iter().enumerate() {
                    let slot = instance * (k / 128) + word / 2;
                    if word % 2 == 0 {
                        packed[slot].lo = value.0;
                    } else {
                        packed[slot].hi = value.0;
                    }
                }
            }
            let bytes = |packed: &[F128]| {
                packed
                    .iter()
                    .flat_map(|v| v.lo.to_le_bytes().into_iter().chain(v.hi.to_le_bytes()))
                    .collect::<Vec<_>>()
            };
            let matrix = |rows: &[AffineBit]| {
                let mut indices = rows
                    .iter()
                    .map(|r| {
                        let mut terms = r.terms.iter().map(|&i| i as usize).collect::<Vec<_>>();
                        if r.constant {
                            terms.push(matrices.constant);
                        }
                        terms
                    })
                    .collect::<Vec<_>>();
                indices.resize_with(k, Vec::new);
                r1cs::SparseBinaryMatrix::new(k, k, indices)
            };
            let a = matrix(&component.layers[0].left);
            let b = matrix(&component.layers[0].right);
            let circuit = matrices.circuit(component);
            let reference =
                lincheck::SparseMatrixCircuit::new(&a, &b).with_const_pin(Some(matrices.constant));
            let weights = (0..k)
                .map(|i| F128::new(i as u64, (i as u64).wrapping_mul(0x123456789)))
                .collect::<Vec<_>>();
            use lincheck::LincheckCircuit;
            assert_eq!(
                circuit.fold_alpha_batched(F128::new(17, 31), &weights),
                reference.fold_alpha_batched(F128::new(17, 31), &weights)
            );
            assert_eq!(circuit.fold_split(&weights), reference.fold_split(&weights));
            assert_eq!(actual.z, bytes(&packed), "z, count={count}");
            assert_eq!(
                actual.a,
                bytes(&r1cs::apply_block_diag_packed(
                    &a,
                    &packed,
                    m,
                    matrices.k_log
                )),
                "A, count={count}"
            );
            assert_eq!(
                actual.b,
                bytes(&r1cs::apply_block_diag_packed(
                    &b,
                    &packed,
                    m,
                    matrices.k_log
                )),
                "B, count={count}"
            );
            assert_eq!(
                actual.linear,
                lincheck::pack_z_lincheck_from_packed(&packed, m, matrices.k_log),
                "lincheck, count={count}"
            );
        }
    }

    #[test]
    fn retained_operands_match_wiring_and_mutation_discards_them() {
        let mut builder = ComponentBuilder::new(0, 3);
        let product = builder.product(Word(0).bits().bit(17), Word(1).bits().bit(63));
        builder.packed_word((0..64).map(|i| Word(0).bits().bit(i).xor(Word(1).bits().bit(i))));
        builder.assert_zero(product.xor(Word(2).bits().bit(5)));
        builder.assert_zero(Word(0).bits().bit(3).xor(AffineBit::constant(true)));
        let built = builder.finish();
        let checks = Checks::new(&built.component).unwrap();
        let mut words = built.witness.allocate(&[u64::MAX, 0x8123456789abcdef, 17]);
        let aux = built.witness.complete_retained(&mut words);
        let mut witness = crate::prover::witness::DenseWitness::completed(words, aux);
        let expected = operands(&built.component, &checks, witness.words());
        assert_eq!(
            witness.check_operands().unwrap(),
            expected.each_ref().map(Vec::as_slice)
        );
        let baseline = generate(&built.component, &checks, checks.m(1), &[Box::new(witness)]);
        let mut words = built.witness.allocate(&[u64::MAX, 0x8123456789abcdef, 17]);
        let aux = built.witness.complete_retained(&mut words);
        witness = crate::prover::witness::DenseWitness::completed(words, aux);
        witness.words_mut()[0].0 ^= 1 << 17;
        assert!(witness.check_operands().is_none());
        let changed = generate(&built.component, &checks, checks.m(1), &[Box::new(witness)]);
        assert_ne!(baseline.a, changed.a);
    }

    #[test]
    fn packed_buffers_and_component_lincheck_match_reference_matrices() {
        let mut builder = ComponentBuilder::new(0, 3);
        let product = builder.product(Word(0).bits().bit(17), Word(1).bits().bit(63));
        builder.assert_zero(product.xor(Word(2).bits().bit(5)));
        builder.assert_zero(Word(0).bits().bit(3).xor(AffineBit::constant(true)));
        compare(&builder.finish().component, &[1, 3, 8, 9, 63, 64, 65, 186]);
        compare(
            &crate::programs::keccak::permutation_component(),
            &[1, 65, 186],
        );
    }
}
