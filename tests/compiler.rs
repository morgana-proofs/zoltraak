#![cfg(feature = "prover")]

mod support;
use rcs::compiler::{ComponentBuilder, Word};
use rcs::prover::witness::DenseWitness;

#[test]
fn flat_carry_constraints_match_unsigned_order_at_boundaries() {
    for strict in [false, true] {
        let mut builder = ComponentBuilder::new(0, 2);
        builder.assert_order(Word(0).low32(), Word(1).low32(), strict);
        let compiled = builder.finish();
        for (a, b) in [
            (0, 0),
            (0, 1),
            (1, 0),
            (1, 1),
            (u32::MAX - 1, u32::MAX),
            (u32::MAX, 0),
            (u32::MAX, u32::MAX),
        ] {
            let mut words = compiled.witness.allocate(&[a as u64, b as u64]);
            compiled.witness.complete(&mut words);
            let witness = DenseWitness::new(words);
            let valid = support::residuals(&compiled.component, &witness)
                .iter()
                .all(|&v| v == 0);
            assert_eq!(
                valid,
                if strict { a < b } else { a <= b },
                "{a}, {b}, strict={strict}"
            );
        }
    }
}

#[test]
fn timestamp_increment_rejects_wraparound() {
    let mut builder = ComponentBuilder::new(0, 1);
    let next = builder.increment(Word(0).low32());
    let compiled = builder.finish();
    for t in [0, 1, u32::MAX - 1, u32::MAX] {
        let mut words = compiled.witness.allocate(&[t as u64]);
        compiled.witness.complete(&mut words);
        assert_eq!(next.read(&words), t.wrapping_add(1) as u64);
        let witness = DenseWitness::new(words);
        let residual = support::residuals(&compiled.component, &witness);
        assert_eq!(residual.iter().all(|&v| v == 0), t != u32::MAX);
    }
}

#[cfg(feature = "flock")]
#[test]
fn packed_linear_words_use_their_existing_identity_c_rows() {
    let mut builder = ComponentBuilder::new(0, 2);
    let out =
        builder.packed_word((0..64).map(|b| Word(0).bits().bit(b).xor(Word(1).bits().bit(b))));
    let compiled = builder.finish();
    // Two inputs, one linear output, one word containing the constant pin.
    assert_eq!(compiled.component.witness_words, 4);
    for inputs in [
        [0, 0],
        [u64::MAX, 0],
        [u64::MAX, u64::MAX],
        [0x123456789abcdef0, 0xfedcba9876543210],
    ] {
        let mut words = compiled.witness.allocate(&inputs);
        let aux = compiled.witness.complete_retained(&mut words);
        assert_eq!(words[out.0 as usize], inputs[0] ^ inputs[1]);
        let ab = aux.operands().unwrap();
        for i in 0..words.len() {
            assert_eq!(ab[0][i] & ab[1][i], words[i]);
        }
    }
}

#[cfg(feature = "flock")]
#[test]
fn reused_linear_rows_preserve_constraints_when_products_occupy_outputs() {
    let mut b = ComponentBuilder::new(0, 1);
    let bit = |j| Word(0).bits().bit(j);
    let p = b.product(bit(0), bit(1));
    b.assert_zero(p.xor(bit(2)));
    b.assert_zero(bit(1).xor(bit(3)));
    b.assert_zero(bit(0).xor(bit(2)).xor(bit(3)).xor(rcs::description::AffineBit::constant(true)));
    b.assert_zero(
        bit(2)
            .xor(bit(3))
            .xor(rcs::description::AffineBit::constant(true)),
    );
    let compiled = b.finish();
    for input in 0u64..16 {
        let mut words = compiled.witness.allocate(&[input]);
        compiled.witness.complete(&mut words);
        let eval = |row: &rcs::description::AffineBit| {
            row.terms.iter().fold(row.constant, |v, &i| {
                v ^ (words[i as usize / 64] >> (i % 64) & 1 != 0)
            })
        };
        let layer = &compiled.component.layers[0];
        let actual = layer
            .left
            .iter()
            .zip(&layer.right)
            .zip(&layer.add)
            .all(|((a, b), c)| (eval(a) & eval(b)) == eval(c));
        let x = |j: u32| (input >> j) & 1u64;
        let expected = (x(0) & x(1)) == x(2)
            && x(1) == x(3)
            && (x(0) ^ x(2) ^ x(3) ^ 1) == 0
            && (x(2) ^ x(3) ^ 1) == 0;
        assert_eq!(actual, expected, "input {input}");
    }
}
