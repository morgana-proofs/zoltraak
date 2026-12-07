//! Keccak-f[1600] as one Flock gate with the ordinary 50-word call port.
//!
//! Every round commits its 1,600 chi products. The state between rounds stays
//! a virtual XOR of earlier bits and is copied into committed bits every
//! `MATERIALIZE` rounds, which keeps the constraint matrices sparse. The last
//! state is written straight into the output words of the call tuple.
use super::lower::{InputWord, Schema, Shape, Term};
use flock_prover::circuit::boolean::{CircuitBuilder, ColumnRole, LinearExpr};
use keccak256::{PI, RC, RHO, ROUNDS};

const BITS: usize = 1600;
/// Rounds between committed copies of the state.
const MATERIALIZE: usize = 2;
const NONE: u32 = u32::MAX;

/// `pi(rho(theta(a)))` on bit positions `z + 64 * lane`.
fn linear(b: &mut CircuitBuilder, a: &[LinearExpr]) -> Vec<LinearExpr> {
    let mut c = Vec::with_capacity(320);
    for x in 0..5 {
        for z in 0..64 {
            c.push(b.xor((0..5).map(|y| a[64 * (x + 5 * y) + z])));
        }
    }
    let mut d = Vec::with_capacity(320);
    for x in 0..5 {
        for z in 0..64 {
            d.push(b.xor2(
                c[64 * ((x + 4) % 5) + z],
                c[64 * ((x + 1) % 5) + (z + 63) % 64],
            ));
        }
    }
    let mut out = vec![b.zero(); BITS];
    for lane in 0..25 {
        let rot = RHO[lane] as usize;
        for z in 0..64 {
            out[64 * PI[lane] + (z + rot) % 64] = b.xor2(a[64 * lane + z], d[64 * (lane % 5) + z]);
        }
    }
    out
}

/// The component's frame holds 25 output lanes, then 25 input lanes. Its call
/// tuple is `[0, id, inputs, outputs]`.
pub(crate) fn shape(id: usize) -> Shape {
    let copies = (ROUNDS - 1) / MATERIALIZE;
    let input_names: Vec<String> = (0..13).map(|i| format!("i{i}")).collect();
    let output_names: Vec<String> = (0..13).map(|i| format!("o{i}")).collect();
    let mut schema = Vec::new();
    for name in &input_names {
        schema.push((name.clone(), ColumnRole::Input, 128, 128));
    }
    schema.push((
        "w".to_string(),
        ColumnRole::Witness,
        BITS * (ROUNDS + copies),
        1,
    ));
    for name in &output_names {
        schema.push((name.clone(), ColumnRole::Output, 128, 128));
    }
    let compiled = CircuitBuilder::compile(Schema(schema), |b, columns| {
        let one = b.one();
        let mut state: Vec<LinearExpr> = (0..BITS)
            .map(|j| columns[j / 128][j % 128].into())
            .collect();
        let mut internal = columns[13].iter().copied();
        for round in 1..=ROUNDS {
            let u = linear(b, &state);
            let mut next = Vec::with_capacity(BITS);
            for j in 0..BITS {
                let (lane, z) = (j / 64, j % 64);
                let along = |k: usize| 64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z;
                let product = internal.next().unwrap();
                let not = b.xor2(u[along(1)], one);
                b.define_and(product, not, u[along(2)]);
                next.push(if lane == 0 && RC[round - 1] >> z & 1 == 1 {
                    b.xor3(u[j], product, one)
                } else {
                    b.xor2(u[j], product)
                });
            }
            if round < ROUNDS && round % MATERIALIZE == 0 {
                for value in &mut next {
                    let copy = internal.next().unwrap();
                    b.define_linear(copy, *value);
                    *value = copy.into();
                }
            }
            state = next;
        }
        assert!(internal.next().is_none());
        // The tuple pairs input lane 24 with output lane 0.
        let outputs = &columns[14..];
        for z in 0..64 {
            b.define_linear(outputs[0][z], columns[12][z]);
        }
        for (j, value) in state.into_iter().enumerate() {
            let at = 64 + j;
            b.define_linear(outputs[at / 128][at % 128], value);
        }
    });
    let mut inputs: Vec<InputWord> = (0..12)
        .map(|k| InputWord::Words(25 + 2 * k, 26 + 2 * k))
        .collect();
    let mut last = [NONE; 128];
    for (z, bit) in last.iter_mut().take(64).enumerate() {
        *bit = 49 * 64 + z as u32;
    }
    inputs.push(InputWord::Bits(Box::new(last)));
    let mut port = vec![Term {
        word: None,
        constant: (0, id as u64),
    }];
    port.extend((0..12).chain(13..26).map(|word| Term {
        word: Some(word),
        constant: (0, 0),
    }));
    Shape {
        frame_words: 50,
        circuit: compiled.circuit().clone(),
        input_names,
        output_names,
        inputs,
        left: vec![],
        right: vec![port],
    }
}
