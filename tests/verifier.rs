use fiat_shamir::{ProverState, Sequential};
use rcs::boolean::BooleanClaim;
use rcs::transcript::{ONE, ProofTranscript, ZERO, dot, eq_kernel, grinding_bits, poly_eval};
use rcs::{E, Proof};

fn transcript<'a>(proof: &'a Proof, label: &[u8]) -> ProofTranscript<'a> {
    ProofTranscript::new(
        proof,
        rcs::Digest(keccak256::hash(label)),
        rcs::Digest([0; 32]),
        true,
    )
}

#[test]
fn sumcheck_uses_characteristic_two_and_binds_every_message() {
    let coefficients = [E::new(5, 7), E::new(8, 2), E::new(3, 4), E::new(9, 1)];
    let claim = coefficients[1] + coefficients[2] + coefficients[3];
    let mut writer = ProverState::<E, Sequential>::from_label(b"sumcheck");
    writer.add_round_poly(&coefficients, false);
    let r = writer.sample();
    let proof = writer.into_proof();
    let mut reader = transcript(&proof, b"sumcheck");
    let reduced = rcs::verifier::sumcheck::verify(&mut reader, claim, 1, 3).unwrap();
    assert_eq!(reduced.point, vec![r]);
    assert_eq!(reduced.value, poly_eval(&coefficients, r));
    reader.finish().unwrap();
    let mut trailing = proof.clone();
    trailing.stream.push(ZERO);
    let mut reader = transcript(&trailing, b"sumcheck");
    rcs::verifier::sumcheck::verify(&mut reader, claim, 1, 3).unwrap();
    assert!(reader.finish().is_err());
}

#[test]
fn rmfe_quadratic_reduction_checks_three_independent_operands() {
    use leanvm_verifier::keccak::{PRODUCT_BITS, RMFE_EMBED};
    let (a, b, c) = (0x9a57u16, 0x5ce3u16, 0x197bu16);
    let embed = |a: u16| {
        (0..16)
            .filter(|&i| a >> i & 1 == 1)
            .fold(0u64, |v, i| v ^ RMFE_EMBED[i] as u64)
    };
    let (ea, eb, ec) = (embed(a), embed(b), embed(c));
    let mul = |a: u64, b: u64| {
        (0..24)
            .filter(|&i| b >> i & 1 == 1)
            .fold(0u64, |v, i| v ^ (a << i))
    };
    let raw = mul(ea, eb) ^ mul(embed(u16::MAX), ec);
    let product: Vec<E> = (0..PRODUCT_BITS)
        .map(|i| if raw >> i & 1 == 1 { ONE } else { ZERO })
        .collect();
    let point = vec![E::new(3, 7), E::new(13, 9), E::new(19, 23), E::new(31, 37)];
    let expected: Vec<E> = (0..16)
        .map(|i| {
            if ((a & b) ^ c) >> i & 1 == 1 {
                ONE
            } else {
                ZERO
            }
        })
        .collect();
    let claim = BooleanClaim {
        value: dot(&eq_kernel(&point), &expected),
        mu: eq_kernel(&point).try_into().unwrap(),
        point: Vec::new(),
        weights: vec![vec![ONE]],
    };
    let layout = rcs::description::Layout {
        x: 0,
        y: 4,
        z: 0,
        product: Default::default(),
        depth: 1,
        tuple_words: 2,
        stack_log: 10,
        words: 1,
        offsets: vec![0],
    };
    let mut writer = ProverState::<E, Sequential>::from_label(b"and");
    writer.add_scalars(&product);
    writer.grind(grinding_bits((PRODUCT_BITS - 1) as u128));
    let s = writer.sample();
    let eval = |bits: u64| {
        poly_eval(
            &(0..24)
                .map(|i| if bits >> i & 1 == 1 { ONE } else { ZERO })
                .collect::<Vec<_>>(),
            s,
        )
    };
    writer.add_scalars(&[eval(ea), eval(eb), eval(ec)]);
    let proof = writer.into_proof();
    let mut reader = transcript(&proof, b"and");
    rcs::verifier::gkr::verify_layer(&mut reader, &claim, &layout).unwrap();
    reader.finish().unwrap();
    let mut corrupt = proof;
    corrupt.stream[0] += ONE;
    assert!(
        rcs::verifier::gkr::verify_layer(&mut transcript(&corrupt, b"and"), &claim, &layout)
            .is_err()
    );
}

#[test]
fn grinding_covers_the_125_bit_target() {
    for degree in [1u128, 2, 8, 9, 46, 128, 1 << 20, 1 << 32] {
        let bits = grinding_bits(degree);
        assert!(degree <= (1u128 << (3 + bits)));
    }
}
#[test]
fn permutation_fingerprint_degree_counts_real_and_virtual_tuples_without_padding() {
    use rcs::description::{AffineBit, Component, Layer, WordSource};
    let tuple = vec![WordSource::Constant(0)];
    let mut entry = Component {
        witness_words: 1,
        initial: vec![AffineBit::wire(0)],
        layers: vec![Layer {
            left: vec![AffineBit::default()],
            right: vec![AffineBit::default()],
            add: vec![AffineBit::wire(0)],
        }],
        residual: vec![AffineBit::wire(0)],
        left: vec![],
        right: vec![tuple.clone(); 4],
    };
    let mut cycle = entry.clone();
    cycle.left = vec![tuple.clone()];
    cycle.right = vec![tuple];
    let mut program = rcs::Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![entry.clone(), cycle],
    };
    let mut statement = rcs::Statement {
        counts: vec![1, 9],
        public_input: vec![],
        initial_ram: vec![vec![0]; 2],
        final_ram: vec![],
        read_once: vec![vec![0]; 3],
        log_inv_rate: 1,
    };
    program.layout(&statement).unwrap();
    let degree = rcs::verifier::product::fingerprint_degree(&program, &statement);
    assert_eq!(degree, 15);
    assert!(degree <= 1u128 << (3 + rcs::transcript::grinding_bits(degree)));
    entry.left.clear();
    program.components.push(entry);
    statement.counts.push(0);
    program.layout(&statement).unwrap();
    assert_eq!(
        rcs::verifier::product::fingerprint_degree(&program, &statement),
        degree
    );
    program.version = 3;
    assert!(program.validate().is_err());
}

#[test]
fn packed_product_blocks_and_selection_match_direct_leaf_evaluations() {
    use rcs::description::{AffineBit, Component, Layer, WordSource};
    use rcs::transcript::{ONE, ZERO};
    fn eq_index(point: &[rcs::E], index: usize) -> rcs::E {
        point.iter().enumerate().fold(ONE, |w, (b, &r)| {
            w * if index >> b & 1 == 1 { r } else { ONE + r }
        })
    }
    let component = |ports: usize, left: bool| Component {
        witness_words: 2,
        initial: vec![AffineBit::wire(0)],
        layers: vec![Layer {
            left: vec![AffineBit::default()],
            right: vec![AffineBit::default()],
            add: vec![AffineBit::wire(0)],
        }],
        residual: vec![AffineBit::wire(0)],
        left: if left {
            (0..ports)
                .map(|i| {
                    vec![
                        WordSource::Witness((i % 2) as u32),
                        WordSource::Constant(i as u64),
                    ]
                })
                .collect()
        } else {
            vec![]
        },
        right: (0..ports)
            .map(|i| {
                vec![
                    WordSource::Constant((i + 3) as u64),
                    WordSource::Witness((i % 2) as u32),
                ]
            })
            .collect(),
    };
    let program = rcs::Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![
            component(1, false),
            component(3, true),
            component(1, true),
            component(0, false),
        ],
    };
    let statement = rcs::Statement {
        counts: vec![1, 3, 257, 0],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let layout = program.layout(&statement).unwrap();
    assert_eq!(layout.operation_vars(), 10);
    for b in layout.product.blocks.iter().flatten() {
        assert_eq!(b.offset % (1 << b.variables()), 0);
    }
    let point = (0..layout.operation_vars())
        .map(|i| rcs::E::new(7 * i as u64 + 3, 13 * i as u64 + 1))
        .collect::<Vec<_>>();
    let gamma = vec![rcs::E::new(11, 3), rcs::E::new(17, 5)];
    let witness = (0..4)
        .map(|c| {
            (0..statement.counts[c])
                .map(|i| {
                    [
                        i as u64 + 71 * c as u64 + 5,
                        3 * i as u64 + 11 * c as u64 + 9,
                    ]
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let mut values = [ZERO; 2];
    for (side, value) in values.iter_mut().enumerate() {
        let mut mask = ZERO;
        for (c, component) in program.components.iter().enumerate() {
            let Some(block) = layout.product.blocks[c] else {
                continue;
            };
            let ports = if side == 0 {
                &component.left
            } else {
                &component.right
            };
            for (i, words) in witness[c].iter().enumerate() {
                for (op, tuple) in ports.iter().enumerate() {
                    let weight = eq_index(&point, block.offset + (i << block.port_vars) + op);
                    mask += weight;
                    *value += weight
                        * rcs::E::sum(tuple.iter().zip(&gamma).map(|(source, &g)| {
                            g * rcs::E::new(
                                match source {
                                    WordSource::Constant(v) => *v,
                                    WordSource::Witness(j) => words[*j as usize],
                                },
                                0,
                            )
                        }));
                }
            }
        }
        assert_eq!(
            mask,
            rcs::verifier::product::active_weight(&program, &statement, &layout, &point, side)
        );
    }
    let claims = rcs::verifier::product::SelectionClaims {
        point,
        values,
        gamma,
    };
    let lambda = rcs::E::new(19, 7);
    let form = rcs::verifier::linear::selection_form(&program, &layout, &claims, lambda);
    let expected = form.value
        + rcs::verifier::linear::selection_constants(
            &program,
            &statement.counts,
            &layout,
            &claims,
            lambda,
        );
    let binary = |index: usize, n: usize| {
        (0..n)
            .map(|b| if index >> b & 1 == 1 { ONE } else { ZERO })
            .collect::<Vec<_>>()
    };
    let mut actual = ZERO;
    for (c, instances) in witness.iter().enumerate() {
        for (i, words) in instances.iter().enumerate() {
            for (j, &word) in words.iter().enumerate() {
                actual += rcs::E::new(word, 0)
                    * form.evaluate(
                        &binary(j, layout.x - 6),
                        &binary(i, layout.y),
                        &binary(c, layout.z),
                    );
            }
        }
    }
    assert_eq!(actual, expected);
}
