use rcs::description::WordSource;
use rcs::dsl::{Builder, Program, Request, Stage, Word};
use rcs::{E, K};

fn c(v: u64) -> Word {
    Word::constant(v)
}

#[test]
fn packed_sums_need_only_the_supplied_words() {
    let mut b = Builder::new(15);
    for j in 0..5 {
        b.assert_add32(b.input(3 * j), b.input(3 * j + 1), b.input(3 * j + 2));
    }
    let p = Program::compile(0, vec![b.finish(&[])]).unwrap();
    let component = &p.source.components[0];
    assert_eq!(p.source.components.len(), 1);
    assert_eq!(component.witness_words, 15);
    let rows = component.local_r1cs().unwrap();
    for (a, b, sum, valid) in [
        (0, 0, 0, true),
        (u32::MAX as u64 - 1, 1, u32::MAX as u64, true),
        (0xffff_ffff, 1, 0, false),
        (9, 7, 15, false),
        (1 << 32, 1, 1, false),
        (1, 1, (1 << 32) + 2, false),
    ] {
        let args = [a, b, sum].repeat(5);
        let result = p.run(0, &args, |_, _, _, _| unreachable!()).unwrap();
        let frame = &result.frames[0][0];
        let bit =
            |r: &rcs::description::AffineBit| WordSource::Affine(vec![r.clone()]).evaluate(frame);
        assert_eq!(
            rows.left
                .iter()
                .zip(&rows.right)
                .zip(&rows.add)
                .all(|((l, r), s)| bit(l) & bit(r) == bit(s)),
            valid
        );
    }
}

#[test]
fn word_operations_and_cross_lane_bits_remain_packed() {
    let mut b = Builder::new(2);
    let (a, x) = (b.input(0), b.input(1));
    let both = b.and(a, x);
    let rotated = b.rotate_left(both, 11);
    let byte = b.slice(rotated, 9, 8);
    let bits: Vec<_> = (0..65u8)
        .map(|i| b.and_bits(a.bit(i % 64), x.bit((i + 23) % 64)))
        .collect();
    let full = b.pack_bits(&bits[..64]);
    let tail = b.pack_bits(&bits[64..]);
    let p = Program::compile(0, vec![b.finish(&[byte, full, tail])]).unwrap();
    // Two inputs, one whole-word AND and 65 scalar ANDs in two more words.
    assert_eq!(p.source.components[0].witness_words, 5);
    let (a, x) = (0xfedc_ba98_7654_3211u64, 0x1234_5678_abad_cafeu64);
    let expected = a & x.rotate_right(23);
    let run = p.run(0, &[a, x], |_, _, _, _| unreachable!()).unwrap();
    assert_eq!(
        run.outputs,
        [((a & x).rotate_left(11) >> 9) & 255, expected, expected & 1]
    );
    #[cfg(feature = "prover")]
    assert!(verifies(
        &p,
        &[&[a, x][..], &run.outputs].concat(),
        &run.frames
    ));
}

#[cfg(feature = "prover")]
fn verifies(program: &Program, public_input: &[u64], frames: &[Vec<Vec<u64>>]) -> bool {
    use rcs::verifier::{BooleanBackend, Profile, pack_frames};
    let tensor = rcs::verifier::Program::from_rcs(
        &program.source,
        Profile {
            boolean: BooleanBackend::Rmfe16,
            ..Profile::default()
        },
    )
    .unwrap();
    let key = rcs::Verifier::new(tensor);
    let st = rcs::Statement {
        counts: frames.iter().map(|f| f.len() as u32).collect(),
        public_input: public_input.to_vec(),
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let (h, words) = pack_frames(key.program(), frames, vec![]).unwrap();
    let proof = key.prove(&st, &h, &words).unwrap();
    key.verify(&st, &h, &proof)
}

#[test]
fn calls_resume_in_order_and_bits_and_fields_can_alternate() {
    let mut root = Builder::new(2);
    let (a, b) = (root.input(0), root.input(1));
    let salt = root.advice("salt", &[a], 1)[0];
    let v = root.call(c(1), &[a, salt], 1)[0];
    let factor = root.advice("factor", &[v, b], 1)[0];
    let out = root.call(c(2), &[v, b, factor], 2);

    let mut first = Builder::new(2);
    let (x, y) = (first.input(0), first.input(1));
    let product = first.mul64(x, y);
    let flag = first.and_bits(product.bit(1), x.bit(6));
    let packed = first.pack_bits(&[flag]);
    let masked = first.mul64(packed, product);
    let answer = first.xor(masked, y);
    let mut second = Builder::new(3);
    let value = second.mul128([second.input(0), second.input(1)], [second.input(2), c(3)]);
    let p = Program::compile(
        0,
        vec![
            root.finish(&out),
            first.finish(&[answer]),
            second.finish(&value),
        ],
    )
    .unwrap();
    assert_eq!(p.source.components.len(), 3);

    let args = [65, 0x4321];
    let salt = 2;
    let factor = 27;
    let product = (K(args[0]) * K(salt)).0;
    assert_eq!((product >> 1) & (args[0] >> 6) & 1, 1);
    let first_result = product ^ salt;
    let expected = E::new(first_result, args[1]) * E::new(factor, 3);
    let mut requests = vec![];
    let run = p
        .run(0, &args, |owner, site, context, needed| {
            assert_eq!((owner, needed), (0, 1));
            requests.push((site, context.to_vec()));
            Ok(vec![match site {
                "salt" => salt,
                "factor" => factor,
                _ => unreachable!(),
            }])
        })
        .unwrap();
    assert_eq!(
        requests,
        [
            ("salt", vec![args[0]]),
            ("factor", vec![first_result, args[1]])
        ]
    );
    assert_eq!(run.outputs, [expected.c0, expected.c1]);
    assert!(run.frames.iter().all(|f| f.len() == 1));

    let Stage::Waiting(Request::Advice { .. }, handle) = p.kernel(0).unwrap().start(&args).unwrap()
    else {
        panic!("first stage")
    };
    assert!(handle.resume(&[]).is_err());
    let Stage::Waiting(_, h) = p.kernel(0).unwrap().start(&args).unwrap() else {
        unreachable!()
    };
    let Stage::Waiting(Request::Call { target, arguments }, h) = h.resume(&[salt]).unwrap() else {
        panic!("first call")
    };
    assert_eq!((target, arguments), (1, vec![65, salt]));
    let Stage::Waiting(Request::Advice { site, context }, h) = h.resume(&[first_result]).unwrap()
    else {
        panic!("second advice")
    };
    assert_eq!((site, context), ("factor", vec![first_result, args[1]]));
    let Stage::Waiting(Request::Call { target, arguments }, h) = h.resume(&[factor]).unwrap()
    else {
        panic!("second call")
    };
    assert_eq!(
        (target, arguments),
        (2, vec![first_result, args[1], factor])
    );
    assert!(matches!(
        h.resume(&run.outputs).unwrap(),
        Stage::Finished(_)
    ));
    #[cfg(feature = "prover")]
    assert!(verifies(
        &p,
        &[&args[..], &run.outputs].concat(),
        &run.frames
    ));
}

#[test]
fn mixed_rows_share_a_single_committed_word() {
    let mut b = Builder::new(0);
    let factors = b.advice("factors", &[], 2);
    let product = b.mul64(factors[0], factors[1]);
    b.assert_bit_eq(product.bit(3), c(1).bit(0));
    let program = Program::compile(0, vec![b.finish(&[])]).unwrap();
    let [component] = program.source.components.as_slice() else {
        panic!("one mixed frame")
    };
    assert!(matches!(
        component.relation,
        rcs::description::Relation::MixedR1cs {
            boolean_words: 1,
            ..
        }
    ));
    assert_eq!(component.witness_words, 3);
    assert!(component.left.is_empty());
    let run = program.run(0, &[], |_, _, _, _| Ok(vec![1, 8])).unwrap();
    assert_eq!(run.frames[0][0], [8, 1, 8]);
    #[cfg(feature = "prover")]
    {
        assert!(verifies(&program, &[], &run.frames));
        let mut bad = run.frames.clone();
        bad[0][0][0] = 24; // bit 3 holds, field product fails
        assert!(!verifies(&program, &[], &bad));
        bad[0][0] = vec![4, 1, 4]; // correct field product, bit 3 fails
        assert!(!verifies(&program, &[], &bad));
    }
}

#[test]
fn dynamic_calls_bind_the_argument_result_split_even_with_an_untrusted_coordinator() {
    let mut root = Builder::new(2);
    let result = root.call(root.input(0), &[root.input(1)], 1);
    let identity = Builder::new(1);
    let result_word = identity.input(0);
    let sink = Builder::new(2);
    let p = Program::compile(
        0,
        vec![
            root.finish(&result),
            identity.finish(&[result_word]),
            sink.finish(&[]),
        ],
    )
    .unwrap();
    assert_eq!(
        p.run(0, &[1, 9], |_, _, _, _| unreachable!())
            .unwrap()
            .outputs,
        [9]
    );
    assert!(p.run(0, &[2, 9], |_, _, _, _| unreachable!()).is_err());
    #[cfg(feature = "prover")]
    {
        // Flattening (one argument, one result) gives the same tuple as (two arguments, no results).
        let Stage::Waiting(_, handle) = p.kernel(0).unwrap().start(&[2, 9]).unwrap() else {
            unreachable!()
        };
        let Stage::Finished(parent) = handle.resume(&[42]).unwrap() else {
            unreachable!()
        };
        let mut forged = p
            .run(2, &[9, 42], |_, _, _, _| unreachable!())
            .unwrap()
            .frames;
        for (id, f) in parent.frames {
            forged[id as usize].push(f);
        }
        assert!(!verifies(&p, &[2, 9, 42], &forged));
    }
}

#[cfg(feature = "prover")]
#[test]
fn mixed_tiles_cover_each_word_once_and_cannot_cross_the_view_boundary() {
    use rcs::verifier::{BooleanBackend, Interval, Profile, pack_frames};
    let mut root = Builder::new(0);
    for _ in 0..17 {
        root.call(c(1), &[], 0);
    }
    let mut leaf = Builder::new(0);
    let factors = leaf.advice("factors", &[], 70);
    let mut v = c(1);
    for f in factors {
        v = leaf.mul64(v, f);
    }
    leaf.assert_bit_eq(v.bit(0), c(1).bit(0));
    let p = Program::compile(0, vec![root.finish(&[]), leaf.finish(&[])]).unwrap();
    let run = p.run(0, &[], |_, _, _, n| Ok(vec![1; n])).unwrap();
    assert_eq!(run.frames[1].len(), 17);
    for boolean in [BooleanBackend::Ordinary, BooleanBackend::Rmfe16] {
        let key = rcs::Verifier::new(
            rcs::verifier::Program::from_rcs(
                &p.source,
                Profile {
                    boolean,
                    ..Default::default()
                },
            )
            .unwrap(),
        );
        let st = rcs::Statement {
            counts: vec![1, 17],
            public_input: vec![],
            initial_ram: vec![],
            final_ram: vec![],
            read_once: vec![],
            log_inv_rate: 1,
        };
        let (h, data) = pack_frames(key.program(), &run.frames, vec![]).unwrap();
        assert_eq!(
            data.len(),
            run.frames.iter().flatten().map(Vec::len).sum::<usize>()
        );
        assert_eq!(key.program().components[1].boolean_words, Some(1));
        let proof = key.prove(&st, &h, &data).unwrap();
        assert!(key.verify(&st, &h, &proof));
        let mut bad = h.clone();
        let tile = bad
            .tiles
            .iter_mut()
            .find(|t| t.component == 1 && t.local.offset < 64)
            .unwrap();
        tile.local = Interval {
            offset: 0,
            free_bits: 7,
        };
        assert!(matches!(
            key.prove(&st, &bad, &data),
            Err(error) if error.path() == rcs::ErrorPath::Proving
                && error.error_type() == rcs::ErrorType::MustNotHappen
                && error.detail() == "tiled source view"
        ));
        let mut bad = h.clone();
        let native = bad
            .tiles
            .iter_mut()
            .find(|t| t.component == 1 && t.local.offset >= 64)
            .unwrap();
        native.source_offset |= 1;
        assert!(matches!(
            key.prove(&st, &bad, &data),
            Err(error) if error.path() == rcs::ErrorPath::Proving
                && error.error_type() == rcs::ErrorType::MustNotHappen
                && error.detail() == "misaligned or out-of-range tiled interval"
        ));
    }
}
