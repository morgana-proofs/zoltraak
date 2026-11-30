#![cfg(all(feature = "prover", not(feature = "flock")))]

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
