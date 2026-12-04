#![cfg(feature = "prover")]

use rcs::compiler::{ComponentBuilder, Word};

fn satisfied(component: &rcs::Component, words: &[u64]) -> bool {
    let bit = |r: &rcs::description::AffineBit| {
        r.terms.iter().fold(r.constant, |a, &i| {
            a ^ (words[i as usize / 64] >> (i % 64) & 1 != 0)
        })
    };
    let layer = component.local_r1cs().unwrap();
    layer
        .left
        .iter()
        .zip(&layer.right)
        .zip(&layer.add)
        .all(|((a, b), c)| bit(a) & bit(b) == bit(c))
}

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
            let valid = satisfied(&compiled.component, &words);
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
        assert_eq!(satisfied(&compiled.component, &words), t != u32::MAX);
    }
}
