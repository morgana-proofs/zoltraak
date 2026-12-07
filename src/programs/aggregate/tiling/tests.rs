use super::*;
use crate::{Statement, Verifier, dsl, programs::xmss_1_layer as xmss, verifier};

#[test]
fn heap_address_is_bound_to_the_aligned_suffix() {
    use address::Width::{Fixed, Selected};
    let mut b = Builder::new(Backend::Dsl, 3, 1);
    let input = wires(0, 3);
    let width = table(&mut b, &input[0], 4);
    let free = table(&mut b, &input[1], 4);
    let byte = b.bits(&input[2], W);
    let packed = address::certify(
        &mut b,
        [&byte, &[], &[], &[]],
        [Selected(&width), Fixed(0), Fixed(0), Fixed(0)],
        [Selected(&free), Fixed(0), Fixed(0), Fixed(0)],
    );
    let Definition::Word { body, .. } = b.finish(Some(0), packed) else {
        unreachable!()
    };
    let dsl = dsl::Program::compile(0, vec![body]).unwrap();
    let key = Verifier::new(verifier::Program::from_rcs(&dsl.source, Default::default()).unwrap())
        .unwrap();
    // Include both suffix boundaries, a partial chunk and the largest heap index.
    for (n, u, byte, index, valid) in [
        (0, 0, 0, 1, true),
        (8, 8, 0, 1, true),
        (W as u64, 0, (1 << W) - 1, (2 << W) - 1, true),
        (5, 2, 12, 11, true),
        (5, 2, 12, 10, false),
        (5, 2, 13, 11, false),
    ] {
        let args = [n, u, byte];
        let run = dsl.run(0, &args, |_, _, _, _| Ok(vec![index])).unwrap();
        let st = Statement {
            counts: vec![1],
            public_input: [n, u, byte, index].to_vec(),
            read_once: vec![],
            initial_ram: vec![],
            final_ram: vec![],
            log_inv_rate: 1,
        };
        let (h, words) = verifier::pack_frames(key.program(), &run.frames, vec![]).unwrap();
        let proof = key.prove(&st, &h, &words).unwrap();
        assert_eq!(
            key.verify(&st, &h, &proof).is_ok(),
            valid,
            "{args:?}, index {index}"
        );
    }
}

#[test]
fn inline_cell_counters_must_advance_without_wraparound() {
    let program =
        verifier::Program::from_rcs(&xmss::program().unwrap(), Default::default()).unwrap();
    let Definition::Word { inputs, body, .. } =
        tile::definition(Layout::from(&program), tile::Kind::Word)
    else {
        unreachable!()
    };
    let dsl = dsl::Program::compile(0, vec![body]).unwrap();
    let checks = dsl.source.components[0].local_r1cs().unwrap();
    for (prev, next, valid) in [
        (0, 1, true),
        (u32::MAX - 1, u32::MAX, true),
        (7, 7, false),
        (u32::MAX, 0, false),
    ] {
        let counter = u64::from(prev) | (u64::from(next) << 32);
        let run = dsl
            .run(0, &vec![0; inputs], |_, _, _, n| {
                Ok([counter, 1, 0].repeat(n / 3))
            })
            .unwrap();
        let row = &run.frames[0][0];
        let bit =
            |x: &crate::description::AffineBit| WordSource::Affine(vec![x.clone()]).evaluate(row);
        assert_eq!(
            checks
                .left
                .iter()
                .zip(&checks.right)
                .zip(&checks.add)
                .all(|((a, b), c)| bit(a) & bit(b) == bit(c)),
            valid
        );
    }
}

#[test]
fn outer_proof_authenticates_inline_reads() {
    use super::super::{AggregateProgram, Segment, tests::fixture};
    let (app, source) = AggregateProgram::build(Backend::Dsl).unwrap();
    let app = app
        .with_signature_witness(
            |host, args| zoltraak_witness::xmss_1_layer::witness_verify_signature(host, args),
        )
        .with_recursive_witness(zoltraak_witness::recursive::PROGRAM_ID, |id, host, args| {
            zoltraak_witness::recursive::run(id, host, args)
        })
        .unwrap();
    for c in &source.components[ROOT..END] {
        assert!(
            c.left
                .iter()
                .chain(&c.right)
                .all(|p| p.first() != Some(&C(super::super::merkle::AUTH)))
        );
    }
    let (pairs, signatures): (Vec<_>, Vec<_>) = fixture::batch_from(16, 3).into_iter().unzip();
    let child = app.prove_direct(&pairs[..2], &signatures[..2]).unwrap();
    let mut parent = app
        .prepare_children(
            &pairs,
            &[Segment::Child(&child), Segment::Singleton(&signatures[2])],
        )
        .unwrap();

    // Move a single read to a different point in the history of the same cell.
    // Its local increment and its products still hold.
    let id = tile::Kind::Bit.id();
    let frame = &mut parent.execution_frames[id][0];
    let tile = &source.components[id];
    for side in [&tile.right, &tile.left] {
        let cell = side.iter().find(|tuple| tuple[0] == C(CELL)).unwrap();
        let counter = &cell[6];
        assert!(counter.evaluate(frame) < 1 << 31);
        let high = counter.bit(31);
        let [wire] = high.terms.as_slice() else {
            panic!("expected a counter bit")
        };
        frame[*wire as usize / 64] ^= 1 << (wire % 64);
    }
    let proof = app.prove_prepared(&pairs, parent).unwrap();
    assert!(app.verify(&pairs, &proof).is_err());
}
