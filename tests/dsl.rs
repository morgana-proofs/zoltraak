use rcs::description::WordSource;
use rcs::dsl::{Builder, Program, Request, Stage, Word};
use rcs::{E, K};

fn c(v: u64) -> Word {
    Word::constant(v)
}

#[test]
fn inline_subcircuits_preserve_aligned_blocks_and_bind_their_inputs() {
    use rcs::dsl::Subcircuit;
    let circuit = Subcircuit::word_and();
    assert_eq!(
        (
            circuit.input_words(),
            circuit.output_words(),
            circuit.witness_words()
        ),
        (2, 1, 4)
    );
    let mut b = Builder::new(2);
    let first = b.subcircuit(&circuit, &[b.input(0), b.input(1)])[0];
    let next = b.subcircuit(&circuit, &[first, b.input(0)])[0];
    let p = Program::compile(0, vec![b.finish(&[first, next])]).unwrap();
    let result = p
        .run(0, &[0xfedc_1234, 0xabcd_5678], |_, _, _, _| unreachable!())
        .unwrap();
    assert_eq!(result.outputs, [0xfedc_1234 & 0xabcd_5678; 2]);
    let component = &p.source.components[0];
    // Two caller inputs are followed by padding, then two complete local frames.
    assert_eq!(component.witness_words, 12);
    let frame = &result.frames[0][0];
    assert_eq!(
        &frame[4..8],
        &[0xfedc_1234, 0xabcd_5678, result.outputs[0], 0]
    );
    assert_eq!(
        &frame[8..12],
        &[result.outputs[0], 0xfedc_1234, result.outputs[1], 0]
    );
    let rows = component.local_r1cs().unwrap();
    let valid = |frame: &[u64]| {
        let bit =
            |r: &rcs::description::AffineBit| WordSource::Affine(vec![r.clone()]).evaluate(frame);
        rows.left
            .iter()
            .zip(&rows.right)
            .zip(&rows.add)
            .all(|((a, b), c)| bit(a) & bit(b) == bit(c))
    };
    assert!(valid(frame));
    let mut bad = frame.clone();
    bad[4] ^= 1;
    assert!(!valid(&bad));
    let mut bad = frame.clone();
    bad[6] ^= 1;
    assert!(!valid(&bad));
    let emitted = p.rust_witness(0, &["root"]).unwrap();
    assert!(emitted.contains("r[6]"));
    assert!(emitted.contains("r[10]"));
    // The five-axis program description reuses the entire 64-row local A map.
    let tensor = rcs::verifier::Program::from_rcs(&p.source, Default::default()).unwrap();
    let key = rcs::Verifier::new(tensor).unwrap();
    let (description, root) = key.tensor_description();
    let mut extended = description.clone();
    let count = extended.node_count();
    let diagonal = extended
        .append_sparse(
            vec![0, 3, 3, 7, 0],
            (0..64).map(|i| (vec![0, i % 8, i / 8, 2 * i, 0], E::ONE)),
        )
        .unwrap();
    assert_eq!(
        extended.node_count(),
        count,
        "whole local matrix was already interned"
    );
    fn occurrences(
        d: &rcs::recursive_tensor::Description,
        node: rcs::recursive_tensor::NodeId,
        target: rcs::recursive_tensor::NodeId,
    ) -> usize {
        if node == target {
            return 1;
        }
        match &d.definition(node).unwrap().contents {
            rcs::recursive_tensor::Contents::Scalar(_) => 0,
            rcs::recursive_tensor::Contents::Sum(patches) => patches
                .iter()
                .map(|p| occurrences(d, p.tensor, target))
                .sum(),
        }
    }
    assert!(occurrences(description, root, diagonal) >= 2);
    #[cfg(feature = "prover")]
    assert!(verifies(
        &p,
        &[&[0xfedc_1234, 0xabcd_5678][..], &result.outputs].concat(),
        &result.frames
    ));
}

#[test]
fn subcircuits_inline_word_field_and_bit_recipes() {
    use rcs::dsl::Subcircuit;
    let mut local = Builder::new(2);
    let product = local.mul64(local.input(0), local.input(1));
    let rotated = local.rotate_left(product, 13);
    let flag = local.and_bits(product.bit(7), local.input(0).bit(2));
    let packed = local.pack_bits(&[flag]);
    let sub = Subcircuit::new(local.finish(&[rotated, packed]));
    let mut b = Builder::new(2);
    let result = b.subcircuit(&sub, &[b.input(0), b.input(1)]);
    let p = Program::compile(0, vec![b.finish(&result)]).unwrap();
    let args = [0xfedc_ba98, 0xabcdef];
    let run = p.run(0, &args, |_, _, _, _| unreachable!()).unwrap();
    let product = (K(args[0]) * K(args[1])).0;
    assert_eq!(
        run.outputs,
        [product.rotate_left(13), (product >> 7) & (args[0] >> 2) & 1]
    );
    #[cfg(feature = "prover")]
    assert!(verifies(
        &p,
        &[&args[..], &run.outputs].concat(),
        &run.frames
    ));
}

#[test]
#[should_panic(expected = "nested subcircuits")]
fn subcircuits_reject_nesting() {
    let mut b = Builder::new(2);
    let out = b.subcircuit(&rcs::dsl::Subcircuit::word_and(), &[b.input(0), b.input(1)]);
    let _ = rcs::dsl::Subcircuit::new(b.finish(&out));
}

#[test]
fn field_only_and_empty_subcircuits_keep_native_word_layout() {
    use rcs::{description::Relation, dsl::Subcircuit};
    let mut discarded = Builder::new(2);
    discarded.mul64(discarded.input(0), discarded.input(1));
    let circuits = [
        (Subcircuit::mul64(), true),
        (Subcircuit::new(discarded.finish(&[])), true),
        (Subcircuit::new(Builder::new(0).finish(&[c(0x1234)])), false),
        (Subcircuit::new(Builder::new(0).finish(&[])), false),
        (
            Subcircuit::new(Builder::new(0).finish(&[]).word_frame()),
            true,
        ),
    ];
    for (circuit, has_field_rows) in circuits {
        let mut b = Builder::new(4);
        let native = b.mul64(b.input(0), b.input(1));
        let args: Vec<_> = (0..circuit.input_words()).map(|i| b.input(i + 2)).collect();
        let mut outputs = vec![native];
        outputs.extend(b.subcircuit(&circuit, &args));
        let program = Program::compile(0, vec![b.finish(&outputs)]).unwrap();
        let source = &program.source;
        let component = &source.components[0];
        let Relation::FieldR1cs { rows } = &component.relation else {
            panic!("native parent with native subcircuit block");
        };
        let block = &component.subcircuits[0];
        assert_eq!(block.bit_rows, None);
        assert_eq!(block.field_rows.is_some(), has_field_rows);
        assert_eq!(block.first_word % (1 << block.log_words), 0);
        assert!(block.first_word + (1 << block.log_words) <= component.witness_words);
        assert!(rows.iter().flatten().all(|form| form.terms.len() <= 2));
        assert_eq!(
            rows.len(),
            1 + circuit.input_words() + usize::from(has_field_rows)
        );
        let encoded = source.to_json().unwrap();
        assert_eq!(rcs::Program::from_json(&encoded).unwrap(), *source);
        let mut legacy: serde_json::Value = serde_json::from_str(&encoded).unwrap();
        legacy["components"][0]
            .as_object_mut()
            .unwrap()
            .remove("subcircuits");
        let bare = rcs::Program::from_json(&legacy.to_string()).unwrap();
        assert!(bare.components[0].subcircuits.is_empty());
        let key = rcs::Verifier::new(
            rcs::verifier::Program::from_rcs(source, Default::default()).unwrap(),
        )
        .unwrap();
        let bare_key = rcs::Verifier::new(
            rcs::verifier::Program::from_rcs(&bare, Default::default()).unwrap(),
        )
        .unwrap();
        let (description, root) = key.tensor_description();
        let (bare_description, bare_root) = bare_key.tensor_description();
        let axes: Vec<Vec<E>> = description
            .axis_bits(root)
            .unwrap()
            .iter()
            .enumerate()
            .map(|(a, &bits)| {
                (0..bits)
                    .map(|i| E::new((7 * a + i + 2) as u64, 3))
                    .collect()
            })
            .collect();
        let axes: Vec<_> = axes.iter().map(Vec::as_slice).collect();
        assert_eq!(
            description.evaluate(root, &axes).unwrap(),
            bare_description.evaluate(bare_root, &axes).unwrap()
        );
        let args = [5, 7, 11, 13];
        let run = program.run(0, &args, |_, _, _, _| unreachable!()).unwrap();
        let mut expected = vec![(K(5) * K(7)).0];
        if circuit.output_words() != 0 {
            expected.push(if circuit.input_words() == 0 {
                0x1234
            } else {
                (K(11) * K(13)).0
            });
        }
        assert_eq!(run.outputs, expected);
        #[cfg(feature = "prover")]
        assert!(verifies(
            &program,
            &[&args[..], &run.outputs].concat(),
            &run.frames
        ));
    }
}

#[test]
fn native_subcircuit_blocks_align_in_mixed_frames_and_promote_on_bit_use() {
    use rcs::{description::Relation, dsl::Subcircuit};
    for bit_use in [false, true] {
        let mut b = Builder::new(4);
        let boolean = b.and(b.input(0), b.input(1));
        let field = b.subcircuit(&Subcircuit::mul64(), &[b.input(2), b.input(3)])[0];
        let output = if bit_use {
            b.and(field, b.input(0))
        } else {
            field
        };
        let program = Program::compile(0, vec![b.finish(&[boolean, output])]).unwrap();
        let component = &program.source.components[0];
        let Relation::MixedR1cs {
            boolean_words,
            constraints,
            rows,
        } = &component.relation
        else {
            panic!("mixed parent");
        };
        let block = &component.subcircuits[0];
        assert_eq!(
            rows.len(),
            3,
            "two field argument copies and one multiplication"
        );
        if bit_use {
            assert!(block.first_word + (1 << block.log_words) <= *boolean_words);
            assert_eq!(constraints.left.len(), 128);
        } else {
            assert_eq!(*boolean_words, 3);
            assert_eq!(constraints.left.len(), 64);
            assert!(block.first_word >= *boolean_words);
            assert_eq!(
                (block.first_word + 63 * boolean_words) % (1 << block.log_words),
                0
            );
            assert!(rows.iter().flatten().all(|form| form.terms.len() <= 2));
        }
        let tensor = rcs::verifier::Program::from_rcs(&program.source, Default::default()).unwrap();
        rcs::Verifier::new(tensor)
            .unwrap()
            .tensor_description();
        let args = [0x1234, 0xabcd, 11, 13];
        let run = program.run(0, &args, |_, _, _, _| unreachable!()).unwrap();
        let product = (K(11) * K(13)).0;
        assert_eq!(
            run.outputs,
            [
                args[0] & args[1],
                if bit_use { product & args[0] } else { product }
            ]
        );
        #[cfg(feature = "prover")]
        assert!(verifies(
            &program,
            &[&args[..], &run.outputs].concat(),
            &run.frames
        ));
    }
}

#[cfg(feature = "prover")]
#[test]
fn zero_input_subcircuit_affine_constraints_are_checked() {
    use rcs::dsl::Subcircuit;
    for (result, expected) in [(6, true), (5, false)] {
        let mut local = Builder::new(0);
        local.assert_mul64(c(2), c(3), c(result));
        let circuit = Subcircuit::new(local.finish(&[]));
        let mut parent = Builder::new(0);
        parent.subcircuit(&circuit, &[]);
        let program = Program::compile(0, vec![parent.finish(&[])]).unwrap();
        let run = program.run(0, &[], |_, _, _, _| unreachable!()).unwrap();
        assert_eq!(verifies(&program, &[], &run.frames), expected);
    }
}

#[test]
fn subcircuits_reject_ports_calls_and_advice() {
    use rcs::dsl::Subcircuit;
    for kind in 0..3 {
        let mut b = Builder::new(1);
        match kind {
            0 => b.send(17, &[b.input(0)]),
            1 => {
                b.call(c(0), &[b.input(0)], 1);
            }
            _ => {
                b.advice("local", &[b.input(0)], 1);
            }
        }
        assert!(std::panic::catch_unwind(|| Subcircuit::new(b.finish(&[]))).is_err());
    }
}

#[test]
fn subcircuit_padding_keeps_unrelated_field_words_compact() {
    use rcs::{description::Relation, dsl::Subcircuit};
    fn build(dead: usize) -> Program {
        let mut local = Builder::new(3);
        let a = local.and(local.input(0), local.input(1));
        let result = local.and(a, local.input(2));
        let larger = Subcircuit::new(local.finish(&[result]));
        assert_eq!(larger.witness_words(), 8);
        let mut b = Builder::new(6);
        let native = b.mul64(b.input(0), b.input(1));
        for _ in 0..dead {
            let _ = b.rotate_left(native, 7);
        }
        let a = b.subcircuit(&Subcircuit::word_and(), &[b.input(2), b.input(3)])[0];
        let out = b.subcircuit(&larger, &[a, b.input(2), b.input(3)])[0];
        let other = b.mul64(b.input(4), b.input(5));
        Program::compile(0, vec![b.finish(&[native, out, other])]).unwrap()
    }
    let p = build(0);
    let redundant = build(17);
    let component = &p.source.components[0];
    assert_eq!(component, &redundant.source.components[0]);
    let Relation::MixedR1cs { boolean_words, .. } = component.relation else {
        panic!("mixed frame")
    };
    assert_eq!(boolean_words, 16);
    assert_eq!(component.witness_words, 22);
    let args = [5, 7, 0x1234, 0xabcd, 11, 13];
    let run = p.run(0, &args, |_, _, _, _| unreachable!()).unwrap();
    let frame = &run.frames[0][0];
    assert_eq!(&frame[4..8], &[args[2], args[3], args[2] & args[3], 0]);
    assert_eq!(&frame[8..11], &[args[2] & args[3], args[2], args[3]]);
    assert_eq!(
        run.outputs,
        [(K(5) * K(7)).0, args[2] & args[3], (K(11) * K(13)).0]
    );
    #[cfg(feature = "prover")]
    assert!(verifies(
        &p,
        &[&args[..], &run.outputs].concat(),
        &run.frames
    ));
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
    let key = rcs::Verifier::new(tensor).unwrap();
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
    key.verify(&st, &h, &proof).is_ok()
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
    use rcs::verifier::{BooleanBackend, Interval, Profile, View, pack_frames};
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
        )
        .unwrap();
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
        key.verify(&st, &h, &proof).unwrap();
        let mut bad = h.clone();
        let tile = bad
            .tiles
            .iter_mut()
            .find(|t| t.component == 1 && t.view == View::Bit)
            .unwrap();
        tile.local = Interval {
            offset: 0,
            free_bits: 7,
        };
        assert!(matches!(
            key.prove(&st, &bad, &data),
            Err(rcs::Error::Statement("tiled source view"))
        ));
    }
}
