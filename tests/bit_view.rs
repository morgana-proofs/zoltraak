use rcs::description::{AffineBit, FieldAffine, Layer, Relation, WordSource};
use rcs::{
    E,
    verifier::{Channel, Profile, Program, SparseProgram, View},
};

fn source() -> rcs::Program {
    let form = |lo, hi| FieldAffine {
        constant: [0, 0],
        terms: vec![(lo, [1, 0]), (hi, [0, 1])],
    };
    let mut a = form(64, 65);
    a.constant = [3, 12];
    for (_, coefficient) in &mut a.terms {
        let value = E::new(coefficient[0], coefficient[1]) * E::new(23, 17);
        *coefficient = [value.c0, value.c1];
    }
    a.terms.push((0, [45, 67]));
    rcs::Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![rcs::Component {
            subcircuits: vec![],
            witness_words: 7,
            relation: Relation::MixedR1cs {
                boolean_words: 1,
                constraints: Layer {
                    left: vec![AffineBit::wire(0)],
                    right: vec![AffineBit::wire(1)],
                    add: vec![AffineBit::wire(2)],
                },
                rows: vec![[a, form(66, 67), form(68, 69)]],
            },
            left: vec![],
            right: vec![
                std::iter::once(WordSource::Constant(0))
                    .chain(std::iter::once(WordSource::Constant(0)))
                    .chain((0..7).map(WordSource::Witness))
                    .collect(),
            ],
        }],
    }
}

#[test]
fn word_promotion_reuses_an_aligned_basis_tensor() {
    use rcs::recursive_tensor::{Description, Patch};
    let mut description = Description::new(2);
    let basis = Program::word_promotion(&mut description, 1).unwrap();
    assert_eq!(basis, Program::word_promotion(&mut description, 1).unwrap());
    assert_eq!(description.node_count(), 8);
    assert_eq!(description.patch_count(), 13);
    let coefficient = E::new(23, 17);
    let matrix = description
        .tensor(
            vec![3, 10],
            vec![Patch::scaled(basis, vec![5, 7], coefficient)],
        )
        .unwrap();
    let row: Vec<_> = (0..3).map(|i| E::new(19 + i, 23)).collect();
    let source: Vec<_> = (0..10).map(|i| E::new(31 + i, 17)).collect();
    let eq = |point: &[E], index: usize| {
        point.iter().enumerate().fold(E::ONE, |acc, (i, r)| {
            acc * if index >> i & 1 == 0 { E::ONE + *r } else { *r }
        })
    };
    let expected = eq(&row, 5)
        * (0..64)
            .map(|bit| coefficient * E::new(1 << bit, 0) * eq(&source, 2 * (64 * 7 + bit)))
            .sum::<E>();
    assert_eq!(
        description.evaluate(matrix, &[&row, &source]).unwrap(),
        expected
    );
    assert!(Program::word_promotion(&mut description, 2).is_err());
}

fn matrix_values(program: &SparseProgram, words: &[u64]) -> Vec<Vec<E>> {
    let component = &program.components[0];
    let mut values = vec![vec![E::ZERO; 1 << program.output_bits]; 8];
    for e in &program.tensor {
        let value = e.column.map_or(E::ONE, |column| {
            let index = column as usize;
            match component.boolean_words {
                Some(prefix) if index >= prefix as usize * 64 => {
                    E::new(words[prefix as usize + index - prefix as usize * 64], 0)
                }
                None if component.view == View::Word => E::new(words[index], 0),
                _ => E::new(words[index / 64] >> (index % 64) & 1, 0),
            }
        });
        values[e.channel as usize][e.row as usize] +=
            E::new(e.coefficient[0], e.coefficient[1]) * value;
    }
    values
}

#[test]
fn bit_preparation_preserves_each_matrix_and_compact_witness() {
    let source = source();
    let old = SparseProgram::from_rcs(&source, Profile::default()).unwrap();
    let bits = SparseProgram::from_rcs_bits(&source, Profile::default()).unwrap();
    assert!(
        bits.components
            .iter()
            .all(|c| c.view == View::Bit && c.boolean_words.is_none())
    );
    for words in [
        [0; 7],
        [u64::MAX; 7],
        [7, 0x87654321, 39, 0xfeed, 12, 25, 78],
    ] {
        assert_eq!(matrix_values(&old, &words), matrix_values(&bits, &words));
    }
    assert_eq!(
        old.tensor
            .iter()
            .filter(|e| matches!(e.channel, Channel::A | Channel::B | Channel::C))
            .filter(|e| e.column.is_some_and(|i| i >= 64))
            .count()
            * 64
            + 2,
        bits.tensor
            .iter()
            .filter(|e| matches!(e.channel, Channel::A | Channel::B | Channel::C))
            .count()
    );
}

#[test]
fn bit_preparation_drops_native_hints_that_lose_alignment() {
    use rcs::description::SubcircuitBlock;
    let mut source = source();
    let aligned = SubcircuitBlock {
        first_word: 0,
        log_words: 0,
        bit_rows: Some((0, 0)),
        field_rows: None,
    };
    source.components[0].subcircuits = vec![
        aligned.clone(),
        SubcircuitBlock {
            first_word: 1,
            log_words: 1,
            bit_rows: None,
            field_rows: Some((0, 0)),
        },
    ];
    // Physical word 1 becomes logical column 64 behind a one-word Boolean prefix.
    let old = SparseProgram::from_rcs(&source, Profile::default()).unwrap();
    assert_eq!(old.subcircuits.len(), 2);
    let old = rcs::Verifier::new(old.compile().unwrap()).unwrap();
    let _ = old.tensor_description();

    let bits = SparseProgram::from_rcs_bits(&source, Profile::default()).unwrap();
    assert_eq!(bits.subcircuits, vec![(0, aligned)]);
    let entries = bits.tensor.clone();
    let key = rcs::Verifier::new(bits.compile().unwrap()).unwrap();
    let (description, root) = key.tensor_description();
    let widths = description.axis_bits(root).unwrap();
    let point: Vec<Vec<E>> = widths
        .iter()
        .enumerate()
        .map(|(axis, &width)| {
            (0..width)
                .map(|i| E::new(23 + i as u64, 31 + axis as u64))
                .collect()
        })
        .collect();
    let eq = |point: &[E], index: usize| {
        point.iter().enumerate().fold(E::ONE, |acc, (i, r)| {
            acc * if index >> i & 1 == 0 { E::ONE + *r } else { *r }
        })
    };
    let mask = (1usize << widths[1]) - 1;
    let expected = entries
        .iter()
        .map(|entry| {
            let row = entry.row as usize;
            E::new(entry.coefficient[0], entry.coefficient[1])
                * eq(&point[0], entry.channel as usize)
                * eq(&point[1], row & mask)
                * eq(&point[2], row >> widths[1])
                * eq(&point[3], entry.column.map_or(1, |i| 2 * i as usize))
                * eq(&point[4], entry.component as usize)
        })
        .sum::<E>();
    let axes: Vec<_> = point.iter().map(Vec::as_slice).collect();
    assert_eq!(description.evaluate(root, &axes).unwrap(), expected);
}

#[cfg(feature = "prover")]
#[test]
fn bit_preparation_proves_native_and_boolean_gates_together() {
    use rcs::{Statement, Verifier, verifier::pack_frames};
    let source = source();
    let a = E::new(0x87654321, 39);
    let b = E::new(0xfeed, 12);
    let c = (E::new(23, 17) * a + E::new(3, 12) + E::new(45, 67)) * b;
    let words = vec![7, a.c0, a.c1, b.c0, b.c1, c.c0, c.c1];
    let statement = Statement {
        counts: vec![1],
        public_input: words.clone(),
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    for profile in [
        rcs::verifier::BooleanBackend::Ordinary,
        rcs::verifier::BooleanBackend::Rmfe16,
    ] {
        let p = Program::from_rcs_bits(
            &source,
            Profile {
                boolean: profile,
                ..Profile::default()
            },
        )
        .unwrap();
        let (header, packed) = pack_frames(&p, &[vec![words.clone()]], vec![]).unwrap();
        assert_eq!(packed.len(), words.len());
        let verifier = Verifier::new(p).unwrap();
        let proof = verifier.prove(&statement, &header, &packed).unwrap();
        verifier.verify(&statement, &header, &proof).unwrap();
        for index in [0, 5] {
            let mut bad = words.clone();
            bad[index] ^= 1;
            let (header, packed) =
                pack_frames(verifier.program(), &[vec![bad.clone()]], vec![]).unwrap();
            let mut st = statement.clone();
            st.public_input = bad;
            let proof = verifier.prove(&st, &header, &packed).unwrap();
            assert!(verifier.verify(&st, &header, &proof).is_err());
        }
    }
}
