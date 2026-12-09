#![cfg(feature = "prover")]

use rcs::dsl::{Builder, Program, Word};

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
        let mut b = Builder::new(2);
        let [a, time] = [b.input(0), b.input(1)];
        let delta = b.advice("time difference", &[], 1)[0];
        let previous = if strict { b.add32(a, Word::constant(1)) } else { a };
        b.assert_add32(previous, delta, time);
        let program = Program::compile(0, vec![b.finish(&[])]).unwrap();
        for (a, b) in [
            (0, 0),
            (0, 1),
            (1, 0),
            (1, 1),
            (u32::MAX - 1, u32::MAX),
            (u32::MAX, 0),
            (u32::MAX, u32::MAX),
        ] {
            let delta = b.wrapping_sub(a).wrapping_sub(u32::from(strict));
            let run = program
                .run(0, &[a.into(), b.into()], |_, _, _, _| Ok(vec![delta.into()]))
                .unwrap();
            let valid = satisfied(&program.source.components[0], &run.frames[0][0]);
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
    let mut b = Builder::new(1);
    let t = b.input(0);
    let next = b.add32(t, Word::constant(1));
    let program = Program::compile(0, vec![b.finish_permutation(&[next])]).unwrap();
    for t in [0, 1, u32::MAX - 1, u32::MAX] {
        let wrapped = t.wrapping_add(1) as u64;
        let run = program.run(0, &[t.into()], |_, _, _, _| unreachable!()).unwrap();
        assert_eq!(run.outputs, [wrapped]);
        assert_eq!(
            satisfied(&program.source.components[0], &run.frames[0][0]),
            t != u32::MAX
        );
    }
}
