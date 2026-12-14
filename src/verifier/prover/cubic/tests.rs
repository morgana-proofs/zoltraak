use super::super::{layer::gate_rows, tables::Values};
use super::*;

// Reference path materializes component gaps and folds every singleton.
fn dense(widths: [usize; 4], rows: Vec<Row>, weight: Weight, kappa: F128) -> Cubic {
    Cubic {
        widths,
        axis: 0,
        rows: Rows::Dense(rows),
        weight,
        kappa,
    }
}

fn point(i: usize) -> F128 {
    let x = (i as u64 + 3).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    F128::new(x, x.rotate_left(23))
}

fn compare(counts: &[usize], widths: [usize; 4]) {
    let [_, z, a, low] = widths;
    let mut parts = vec![];
    for (c, &n) in counts.iter().enumerate() {
        let mut part = Part {
            n,
            input: vec![],
            channels: Default::default(),
        };
        // Leave holes within rows and make component 3 entirely zero.
        for (channel, gates) in [5, 2, 1].into_iter().enumerate() {
            for gate in 0..gates.min(1 << a) {
                let values = (0..n).map(|i| {
                    if c == 3 || (i + c + gate) % 7 == 1 {
                        F128::ZERO
                    } else {
                        point(i + 521 * (gate + 8 * (channel + 3 * c)))
                    }
                });
                part.channels[channel].push(Values::Fields(values.collect()));
            }
        }
        parts.push(part);
    }
    let weight = || Weight {
        scale: point(12),
        axes: std::array::from_fn(|d| (0..1 << widths[d]).map(|i| point(i + 73 * d)).collect()),
    };
    for edges in [false, true] {
        let run = |mut state: Cubic| {
            let mut messages = vec![];
            for (axis, bits) in widths.into_iter().enumerate() {
                if axis != 0 {
                    state.next();
                }
                for bit in 0..bits {
                    messages.push(state.message());
                    state.bind(match (edges, bit) {
                        (true, 0) => F128::ZERO,
                        (true, 1) => F128::ONE,
                        _ => point(101 + messages.len()),
                    });
                }
            }
            (messages, state.value())
        };
        let rows = || gate_rows(&parts, 0, z, a, low);
        for kappa in [F128::ONE, point(19), F128::ZERO] {
            let expected = run(dense(widths, rows(), weight(), kappa));
            let mut reversed = rows();
            reversed.reverse();
            assert_eq!(run(Cubic::new(widths, reversed, weight(), kappa)), expected);
            if low == 6 && kappa == F128::ONE {
                assert_eq!(run(Cubic::native(widths, &parts, weight())), expected);
            }
        }
    }
}

#[test]
fn ragged_rows_match_every_dense_round() {
    let counts = [1, 17, 0, 32, 63, 64, 65, 0, 127, 128, 129, 257];
    compare(&counts, [3, 4, 3, 6]);
    compare(&counts, [5, 4, 3, 4]);
    compare(&counts, [9, 4, 3, 0]);
}

#[test]
fn singletons_and_empty_axes_match_every_dense_round() {
    compare(&[13], [0, 0, 0, 6]);
    compare(&[1, 0, 13], [4, 2, 0, 6]);
    compare(&[0], [1, 0, 0, 6]);
    compare(&[0, 0, 0, 1], [0, 2, 0, 0]);
}

#[test]
fn sparse_high_gate_numbers_keep_their_original_coordinates() {
    // Only two live gates in a span of 4096. Exercise the sort fallback
    // with unsorted slots and a missing left sibling.
    let widths = [0, 3, 12, 0];
    let weight = || Weight {
        scale: point(4),
        axes: std::array::from_fn(|d| (0..1 << widths[d]).map(point).collect()),
    };
    let rows = || {
        [(4095, 7), (2, 4), (4095, 2), (2, 5)]
            .into_iter()
            .map(|(gate, component)| Row {
                index: gate << 3 | component,
                values: vec![[point(gate), point(component), point(gate + component)]],
            })
            .collect()
    };
    let mut dense = dense(widths, rows(), weight(), F128::ONE);
    let mut packed = Cubic::new(widths, rows(), weight(), F128::ONE);
    for &bits in &widths[1..] {
        dense.next();
        packed.next();
        for i in 0..bits {
            assert_eq!(packed.message(), dense.message());
            let r = point(27 + i);
            dense.bind(r);
            packed.bind(r);
        }
    }
    assert_eq!(packed.value(), dense.value());
}
