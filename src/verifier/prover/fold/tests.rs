use super::*;
use crate::transcript::{ONE, ZERO, eq_eval};
use crate::verifier::{
    Accumulator, Channel, ChildObligations, Component, Entry, Profile, SparseProgram,
    TemplateClaim, View, tensor::Operands,
};

// The whole tensor would need 2^69 cells. Its sparse support has holes on
// both axes, an affine column, repeated entries and extension coefficients.
#[test]
fn sparse_wide_axes_and_independent_tuple_words() {
    let entry = |channel, row, column, component, coefficient| Entry {
        channel,
        row,
        column,
        component,
        coefficient,
    };
    let repeated = entry(Channel::A, u32::MAX, Some(9), 0, [5, 19]);
    let key = Verifier::new(
        SparseProgram {
            profile: Profile {
                x_max: 32,
                ..Profile::default()
            },
            entry: 0,
            input_bits: 32,
            output_bits: 32,
            tuple_words: 1025,
            components: vec![
                Component {
                    boolean_words: None,
                    view: View::Word,
                    keccak: false,
                    slots: [2, 0],
                },
                Component {
                    boolean_words: None,
                    view: View::Bit,
                    keccak: false,
                    slots: [0, 0],
                },
            ],
            subcircuits: vec![],
            tensor: vec![
                repeated,
                repeated,
                entry(Channel::A, u32::MAX, Some(9), 0, [7, 13]),
                entry(Channel::C, 37, None, 0, [41, 0]),
                entry(Channel::Left, 2048 + 1024, Some(u32::MAX), 0, [3, 23]),
                entry(Channel::BitB, 513, Some(42), 1, [1, 0]),
            ],
        }
        .compile()
        .unwrap(),
    )
    .unwrap();
    let coordinates = |count: usize, seed: u64| {
        (0..count as u64)
            .map(|i| E::new(seed + 19 * i, 7 * seed + i))
            .collect::<Vec<_>>()
    };
    let sum = |weight: &dyn Fn(&[E]) -> E| {
        key.entries()
            .map(|e| {
                let source = e.column.map_or(1, |c| 2 * u128::from(c));
                let column = (u128::from(e.component) << 33) | source;
                let row = (u128::from(e.row) << 3) | e.channel as u128;
                let index = (column << 35) | row;
                let vertex = (0..69)
                    .map(|i| if index >> i & 1 == 0 { ZERO } else { ONE })
                    .collect::<Vec<_>>();
                e.value() * weight(&vertex)
            })
            .fold(ZERO, |sum, value| sum + value)
    };
    let point = coordinates(key.program().tensor_dimension(), 31);
    let old = Accumulator {
        program_id: key.id,
        value: sum(&|x| eq_eval(&point, x)),
        point,
    };
    let mut q = TemplateClaim {
        identity: key.id,
        operands: Operands {
            native: coordinates(32, 17),
            boolean: coordinates(32, 81),
            slot: coordinates(1, 5),
            gamma: coordinates(1025, 7),
            scales: std::array::from_fn(|i| E::new(i as u64 + 1, 9)),
        },
        u: coordinates(33, 79),
        z0: coordinates(1, 89),
        z: coordinates(1, 91),
        value: ZERO,
    };
    q.value = sum(&|x| q.weight(key.program(), x));
    let mut inherited = key.empty_matrix_pair().unwrap();
    inherited.tensor = old;
    let mut children = [FoldChild {
        inherited,
        fresh: ChildObligations {
            tensor: q,
            keccak: vec![],
        },
    }];
    let proof = key.prove_child_fold(&children).unwrap();
    let opening = key.fold_children(&children, &proof).unwrap();
    assert_eq!(
        opening.tensor.value,
        sum(&|x| eq_eval(&opening.tensor.point, x))
    );
    key.decide_pair(&opening).unwrap();
    children[0].inherited.tensor.value += ONE;
    assert!(key.fold_children(&children, &proof).is_err());
}
