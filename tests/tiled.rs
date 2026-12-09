#![cfg(feature = "prover")]
use rcs::{
    Statement,
    verifier::{self, BooleanBackend, Profile, pack_frames},
};
fn st(n: Vec<u32>, public_input: Vec<u64>) -> Statement {
    Statement {
        counts: n,
        public_input,
        read_once: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        log_inv_rate: 1,
    }
}
fn permutation(backend: BooleanBackend, damaged: bool) {
    let k = rcs::programs::keccak::callable_permutation(0);
    let program = rcs::Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![k],
    };
    let p = verifier::Program::from_rcs(
        &program,
        Profile {
            boolean: backend,
            ..Profile::default()
        },
    )
    .unwrap();
    let input = std::array::from_fn::<_, 25, _>(|j| ((j + 13) * 87997) as u64);
    let mut output = input;
    keccak256::keccak_f(&mut output);
    if damaged {
        output[24] ^= 1 << 63;
    }
    let statement = st(vec![1], [input, output].concat());
    let (header, words) = pack_frames(&p, &[vec![[output, input].concat()]], vec![]).unwrap();
    assert_eq!(words.len(), 75);
    let verifier = verifier::Verifier::new(p).unwrap();
    let proof = verifier.prove(&statement, &header, &words).unwrap();
    let decision = verifier.verify(&statement, &header, &proof);
    if damaged {
        assert!(decision.is_err());
    } else {
        decision.unwrap();
    }
}
#[test]
fn checkpointed_keccak_with_ordinary_r1cs() {
    permutation(BooleanBackend::Ordinary, false);
}

#[test]
fn all_children_and_rounds_share_one_matrix_sumcheck() {
    use rcs::verifier::FoldChild;
    let perm = rcs::programs::keccak::callable_permutation(0);
    let source = rcs::Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![perm],
    };
    let key = rcs::Verifier::new(verifier::Program::from_rcs(&source, Profile::default()).unwrap())
        .unwrap();
    let old = key.empty_matrix_pair().unwrap();
    key.decide_pair(&old).unwrap();
    let mut children = Vec::new();
    for salt in [7, 19] {
        let input = std::array::from_fn::<_, 25, _>(|j| (j as u64 + 13) * salt);
        let mut output = input;
        keccak256::keccak_f(&mut output);
        let statement = st(vec![1], [input, output].concat());
        let (header, words) =
            pack_frames(key.program(), &[vec![[output, input].concat()]], vec![]).unwrap();
        let proof = key.prove(&statement, &header, &words).unwrap();
        let eager = key.child_obligations(&statement, &header, &proof).unwrap();
        assert_eq!(eager.keccak.len(), 12);
        let advice = eager.keccak.iter().map(|r| r.value).collect::<Vec<_>>();
        let fresh = key
            .defer_child(&statement, &header, &proof, &advice)
            .unwrap();
        assert_eq!(eager.keccak, fresh.keccak);
        assert!(
            key.defer_child(&statement, &header, &proof, &advice[..11])
                .is_err()
        );
        let mut bad = advice;
        bad[11] += rcs::transcript::ONE;
        assert!(key.defer_child(&statement, &header, &proof, &bad).is_err());
        children.push(FoldChild {
            inherited: old.clone(),
            fresh,
        });
    }
    let proof = key.prove_child_fold(&children).unwrap();
    let pair = key.fold_children(&children, &proof).unwrap();
    key.decide_pair(&pair).unwrap();
    assert_eq!(
        proof.len() / 16,
        2 * key.program().tensor_dimension().max(22) + 2
    );
    assert!(key.fold_children(&children[..1], &proof).is_err());
    children[0].inherited = pair.clone();
    let next = key.prove_child_fold(&children).unwrap();
    key.decide_pair(&key.fold_children(&children, &next).unwrap())
        .unwrap();
    children.swap(0, 1);
    assert!(key.fold_children(&children, &next).is_err());
    let mut bad = pair;
    bad.keccak_value += rcs::transcript::ONE;
    assert!(key.decide_pair(&bad).is_err());
}
#[test]
fn checkpointed_keccak_with_rmfe_r1cs() {
    permutation(BooleanBackend::Rmfe16, false);
}
#[test]
fn consistently_wrong_last_output_lane_fails() {
    permutation(BooleanBackend::Rmfe16, true);
}

/// The second half and the call tuple agree with an alternate permutation.
/// Only the transition from the actual input to the committed midpoint is false.
#[test]
fn midpoint_is_bound_as_the_output_of_the_first_half() {
    let program = rcs::Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![rcs::programs::keccak::callable_permutation(0)],
    };
    let p = verifier::Program::from_rcs(&program, Profile::default()).unwrap();
    let input = [0; 25];
    let mut other = input;
    other[24] = 1 << 63;
    let mut output = other;
    keccak256::keccak_f(&mut output);
    let (h, mut claimed) = pack_frames(&p, &[vec![[output, input].concat()]], vec![]).unwrap();
    let (_, alternate) = pack_frames(&p, &[vec![[output, other].concat()]], vec![]).unwrap();
    for t in &h.tiles {
        if t.local.offset < 1600 {
            let start = t.source_offset as usize / 64;
            let end = start + (1usize << t.local.free_bits) / 64;
            claimed[start..end].copy_from_slice(&alternate[start..end]);
        }
    }
    let v = verifier::Verifier::new(p).unwrap();
    let st = st(vec![1], [input, output].concat());
    let proof = v.prove(&st, &h, &claimed).unwrap();
    assert!(v.verify(&st, &h, &proof).is_err());
}

#[test]
fn checkpoint_in_the_last_partial_packed_block_is_authenticated() {
    use rcs::description::{FieldAffine, Relation, WordSource::Constant};
    const N: usize = 257;
    let input = [1; 25];
    let mut output = input;
    keccak256::keccak_f(&mut output);
    let port = [vec![0, 1], input.to_vec(), output.to_vec()]
        .concat()
        .into_iter()
        .map(Constant)
        .collect::<Vec<_>>();
    let caller = rcs::Component {
        witness_words: 1,
        relation: Relation::FieldR1cs {
            rows: vec![std::array::from_fn(|_| FieldAffine::default())],
        },
        left: vec![port; N],
        right: vec![vec![Constant(0), Constant(0)]],
    };
    let program = rcs::Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![caller, rcs::programs::keccak::callable_permutation(1)],
    };
    let p = verifier::Program::from_rcs(
        &program,
        Profile {
            boolean: BooleanBackend::Rmfe16,
            ..Profile::default()
        },
    )
    .unwrap();
    let frames = [vec![vec![0]], vec![[output, input].concat(); N]];
    let (h, mut words) = pack_frames(&p, &frames, vec![]).unwrap();
    assert_eq!(words.len(), 75 * N + 1);
    let v = verifier::Verifier::new(p).unwrap();
    let st = st(vec![1, N as u32], vec![]);
    let proof = v.prove(&st, &h, &words).unwrap();
    v.verify(&st, &h, &proof).unwrap();
    let tail = h
        .tiles
        .iter()
        .find(|t| t.component == 1 && t.instance_bits == 0 && t.local.offset == 1536)
        .unwrap();
    words[tail.source_offset as usize / 64] ^= 1 << 63;
    let proof = v.prove(&st, &h, &words).unwrap();
    assert!(v.verify(&st, &h, &proof).is_err());
}

fn two_component(
    backend: BooleanBackend,
) -> (verifier::Verifier, Statement, verifier::Header, Vec<u64>) {
    use rcs::description::{AffineBit, FieldAffine, Layer, Relation, WordSource::*};
    let coefficient = [23, 17];
    let x = FieldAffine {
        constant: [3, 12],
        terms: vec![(0, coefficient)],
    };
    let one = FieldAffine {
        constant: [1, 0],
        terms: vec![],
    };
    let child = vec![Constant(0), Constant(1), Witness(0)];
    let caller = rcs::Component {
        witness_words: 1,
        relation: Relation::FieldR1cs {
            rows: vec![[x.clone(), one, x]],
        },
        left: vec![child.clone(); 17],
        right: vec![vec![Constant(0), Constant(0), Witness(0)]],
    };
    let bits = Layer {
        left: vec![AffineBit::wire(1)],
        right: vec![AffineBit::constant(true)],
        add: vec![AffineBit::wire(1)],
    };
    let callee = rcs::Component {
        witness_words: 1,
        relation: Relation::R1cs { constraints: bits },
        left: vec![],
        right: vec![child],
    };
    let program = rcs::Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![caller, callee],
    };
    let p = verifier::Program::from_rcs(
        &program,
        Profile {
            boolean: backend,
            ..Profile::default()
        },
    )
    .unwrap();
    let st = st(vec![1, 17], vec![111]);
    let (header, words) = pack_frames(&p, &[vec![vec![111]], vec![vec![111]; 17]], vec![]).unwrap();
    (verifier::Verifier::new(p).unwrap(), st, header, words)
}

#[test]
fn mixed_views_batched_rounds_and_accumulation() {
    for backend in [BooleanBackend::Ordinary, BooleanBackend::Rmfe16] {
        let (v, st, h, w) = two_component(backend);
        let p = v.prove(&st, &h, &w).unwrap();
        let q = v.verify_core(&st, &h, &p).unwrap();
        v.decide_fresh(&q).unwrap();
        // This program finishes its tensor coordinates before the carried
        // Keccak matrix. The remaining joint rounds bind its zero-padding.
        assert!(v.program().tensor_dimension() < 22);
        let children = [verifier::FoldChild {
            inherited: v.empty_matrix_pair().unwrap(),
            fresh: verifier::ChildObligations {
                tensor: q.clone(),
                keccak: vec![],
            },
        }];
        let joint = v.prove_child_fold(&children).unwrap();
        v.decide_pair(&v.fold_children(&children, &joint).unwrap())
            .unwrap();
        let f = v.prove_fold(&[], std::slice::from_ref(&q)).unwrap();
        let acc = v.fold(&[], std::slice::from_ref(&q), &f).unwrap();
        v.decide_accumulator(&acc).unwrap();
        let f = v
            .prove_fold(std::slice::from_ref(&acc), std::slice::from_ref(&q))
            .unwrap();
        let a = v
            .fold(std::slice::from_ref(&acc), std::slice::from_ref(&q), &f)
            .unwrap();
        v.decide_accumulator(&a).unwrap();
        let mut wrong = acc;
        wrong.value += rcs::transcript::ONE;
        assert!(v.fold(&[wrong], &[q], &f).is_err());
        let mut wrong = st.clone();
        wrong.public_input[0] ^= 1;
        let bad = v.prove(&wrong, &h, &w).unwrap();
        assert!(v.verify(&wrong, &h, &bad).is_err());
        let mut overlap = h.clone();
        overlap.tiles.extend_from_slice(&h.tiles[..1]);
        overlap.tiles.extend_from_slice(&h.tiles[..1]);
        let p = v.prove(&st, &overlap, &w).unwrap();
        v.verify(&st, &overlap, &p).unwrap();
    }
}

#[test]
fn both_views_can_read_the_unwritten_zero_suffix() {
    let (v, mut st, mut h, words) = two_component(BooleanBackend::Rmfe16);
    // Both views open across many absent WHIR lanes, with a live prefix shorter than one lane.
    h.word_bits = 16;
    for live in [words.as_slice(), &[]] {
        if live.is_empty() {
            st.public_input.fill(0);
        }
        let implicit = v.prove(&st, &h, live).unwrap();
        v.verify(&st, &h, &implicit).unwrap();
        let mut explicit = live.to_vec();
        explicit.resize(1 << h.word_bits, 0);
        let full = v.prove_owned(&st, &h, explicit).unwrap();
        v.verify(&st, &h, &full).unwrap();
        // Both encodings commit to the same padded table. The shorter opening
        // omits the known zero lanes from each authenticated level-zero row.
        assert_eq!(&implicit[..32], &full[..32]);
        assert_eq!((implicit.last(), full.last()), (Some(&1), Some(&64)));
        assert!(implicit.len() < full.len());
        for lanes in [0, 2, 65] {
            let mut damaged = implicit.clone();
            *damaged.last_mut().unwrap() = lanes;
            assert!(v.verify(&st, &h, &damaged).is_err());
        }
    }
}

#[test]
fn overlapping_tiles_add_in_each_view_of_the_shared_opening() {
    let (key, st, mut header, words) = two_component(BooleanBackend::Rmfe16);
    let repeated = header.tiles.clone();
    header.tiles.extend(repeated.iter().copied());
    let cancelled = key.prove(&st, &header, &words).unwrap();
    assert!(key.verify(&st, &header, &cancelled).is_err());
    header.tiles.extend(repeated);
    let restored = key.prove_owned(&st, &header, words).unwrap();
    key.verify(&st, &header, &restored).unwrap();
}

#[test]
fn initial_support_includes_affine_only_components() {
    use verifier::{Channel, Component, Entry, Program, View};
    let p = Program {
        profile: Profile::default(),
        entry: 0,
        input_bits: 0,
        output_bits: 1,
        tuple_words: 2,
        components: vec![Component {
            boolean_words: None,
            view: View::Word,
            keccak: false,
            slots: [0, 1],
        }],
        tensor: vec![Entry {
            channel: Channel::A,
            row: 0,
            column: None,
            component: 0,
            coefficient: [1, 0],
        }],
    };
    let s = st(vec![1], vec![]);
    let h = verifier::Header {
        word_bits: 0,
        instance_bits: 0,
        tiles: vec![],
        final_times: vec![],
    };
    let v = verifier::Verifier::new(p).unwrap();
    let proof = v.prove(&s, &h, &[]).unwrap();
    v.verify(&s, &h, &proof).unwrap();
    let mut extra = proof.clone();
    extra.extend([0; 16]);
    assert!(v.verify(&s, &h, &extra).is_err());
}

#[test]
fn xmss_dispatchers_use_one_permutation_and_bind_the_statement() {
    #[allow(dead_code)]
    #[path = "../examples/support/xmss_fixture.rs"]
    mod fixture;
    #[allow(dead_code)]
    #[path = "../examples/xmss/program.rs"]
    mod program;
    use rcs::description::WordSource::Constant;

    let xmss = program::program().unwrap();
    assert_eq!(
        xmss.program
            .source
            .components
            .iter()
            .filter(|c| c.is_keccak())
            .count(),
        1
    );
    let permutation = xmss.program.source.components.len() - 1;
    assert!(xmss.program.source.components[permutation].is_keccak());
    for adapter in &xmss.program.source.components[permutation - 2..permutation] {
        let call = adapter.left.iter().find(|tuple| {
            matches!(tuple.as_slice(), [Constant(0), Constant(id), ..] if *id == permutation as u64)
        }).expect("Keccak call tuple");
        assert_eq!(call.len(), 52);
    }
    let (empty, header, words) = xmss.solve(&[], &[]).unwrap();
    assert_eq!(empty.counts.last(), Some(&0));
    let proof = xmss.verifier.prove(&empty, &header, &words).unwrap();
    xmss.verifier.verify(&empty, &header, &proof).unwrap();
    let (claim, signature) = fixture::known_answer();
    let (mut s, h, words) = xmss.solve(&[claim], &[signature]).unwrap();
    assert_eq!(s.counts.last(), Some(&100));
    let proof = xmss.verifier.prove(&s, &h, &words).unwrap();
    xmss.verifier.verify(&s, &h, &proof).unwrap();
    s.read_once[0][0] ^= 1;
    let wrong = xmss.verifier.prove(&s, &h, &words).unwrap();
    assert!(xmss.verifier.verify(&s, &h, &wrong).is_err());
}

#[test]
fn valid_permutation_and_balanced_calls_still_check_the_other_boolean_rows() {
    use rcs::description::{AffineBit, Layer, Relation, WordSource};
    let callee = rcs::programs::keccak::callable_permutation(1);
    let caller = rcs::Component {
        witness_words: 51,
        relation: Relation::R1cs {
            constraints: Layer {
                left: vec![AffineBit::default()],
                right: vec![AffineBit::default()],
                add: vec![AffineBit::wire(50 * 64)],
            },
        },
        left: callee.right.clone(),
        right: vec![vec![WordSource::Constant(0), WordSource::Constant(0)]],
    };
    let program = rcs::Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![caller, callee],
    };
    let input = [3u64; 25];
    let mut output = input;
    keccak256::keccak_f(&mut output);
    let frame = [output, input].concat();
    let statement = st(vec![1, 1], vec![]);
    for boolean in [BooleanBackend::Ordinary, BooleanBackend::Rmfe16] {
        let verifier = verifier::Verifier::new(
            verifier::Program::from_rcs(
                &program,
                Profile {
                    boolean,
                    ..Profile::default()
                },
            )
            .unwrap(),
        )
        .unwrap();
        for flag in [0, 1] {
            let mut caller = frame.clone();
            caller.push(flag);
            let (h, w) = pack_frames(
                verifier.program(),
                &[vec![caller], vec![frame.clone()]],
                vec![],
            )
            .unwrap();
            let p = verifier.prove(&statement, &h, &w).unwrap();
            let result = verifier.verify(&statement, &h, &p);
            if flag == 0 {
                result.unwrap();
            } else {
                assert!(result.is_err());
            }
        }
    }
}

#[test]
fn subword_tile_binds_a_single_bit_inside_a_committed_word() {
    use verifier::{Channel, Component, Entry, Header, Interval, Program, Tile, View};
    let p = Program {
        profile: Profile::default(),
        entry: 0,
        input_bits: 1,
        output_bits: 2,
        tuple_words: 3,
        components: vec![Component {
            boolean_words: None,
            view: View::Bit,
            keccak: false,
            slots: [0, 1],
        }],
        tensor: vec![Entry {
            channel: Channel::Right,
            row: 2,
            column: Some(1),
            component: 0,
            coefficient: [1, 0],
        }],
    };
    let v = verifier::Verifier::new(p).unwrap();
    let h = Header {
        word_bits: 0,
        instance_bits: 0,
        final_times: vec![],
        tiles: vec![Tile {
            view: View::Bit,
            component: 0,
            instance_bits: 0,
            local: Interval {
                offset: 1,
                free_bits: 0,
            },
            source_offset: 37,
        }],
    };
    let s = st(vec![1], vec![1]);
    let proof = v.prove(&s, &h, &[1 << 37]).unwrap();
    v.verify(&s, &h, &proof).unwrap();
    let wrong = v.prove(&s, &h, &[1 << 36]).unwrap();
    assert!(v.verify(&s, &h, &wrong).is_err());
}
