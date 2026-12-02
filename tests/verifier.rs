use fiat_shamir::{ProverState, Sequential};
#[cfg(not(feature = "flock"))]
use rcs::boolean::BooleanClaim;
#[cfg(not(feature = "flock"))]
use rcs::transcript::{ONE, dot, eq_kernel};
use rcs::transcript::{ProofTranscript, ZERO, grinding_bits, poly_eval};
use rcs::{E, Proof};

#[test]
fn xmss_domain_constant_matches_the_offline_program_identifier() {
    let domain = rcs::programs::xmss::program().digest().unwrap();
    assert_eq!(domain, rcs::programs::xmss::PROGRAM_DOMAIN);
}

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
#[cfg(not(feature = "flock"))]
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
    let layout = rcs::gkr_layout::GkrLayer {
        x: 0,
        y: 4,
        z: 0,
        components: vec![0],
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
    rcs::verifier::gkr::verify_layer(&mut reader, &claim, &layout, false).unwrap();
    reader.finish().unwrap();
    let mut corrupt = proof;
    corrupt.stream[0] += ONE;
    assert!(
        rcs::verifier::gkr::verify_layer(&mut transcript(&corrupt, b"and"), &claim, &layout, false)
            .is_err()
    );
}

#[test]
fn grinding_covers_the_125_bit_target() {
    // An entering output also uses each pack challenge linearly. Its combined
    // degree is4; the donor's degree3 pack message has exactly the same grind.
    assert_eq!(grinding_bits(3), grinding_bits(4));
    for degree in [1u128, 2, 3, 4, 8, 9, 46, 69, 128, 1 << 20, 1 << 32] {
        let bits = grinding_bits(degree);
        assert!(degree <= (1u128 << (3 + bits)));
    }
}

#[test]
fn native_output_activation_accounts_for_both_uses_of_the_embedding_point() {
    let ordinary = rcs::verifier::gkr::projection_degree(false);
    let activation = rcs::verifier::gkr::projection_degree(true);
    assert_eq!(ordinary, 46);
    assert_eq!(activation, ordinary + 23);
    assert_eq!(grinding_bits(ordinary), 3);
    assert_eq!(grinding_bits(activation), 4);
    // A new multilinear residual adds at most one to each cubic sumcheck
    // coordinate's error degree. Both it and cubic batching fit the base budget.
    assert_eq!(grinding_bits(4), 0);
}
#[test]
fn permutation_fingerprint_degree_counts_real_and_virtual_tuples_without_padding() {
    use rcs::description::{AffineBit, Component, Layer, WordSource};
    let tuple = vec![WordSource::Constant(0)];
    let mut entry = Component {
        relation: Default::default(),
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
    rcs::Verifier::new(&program, rcs::Digest([0; 32]))
        .unwrap()
        .layout(&statement)
        .unwrap();
    let degree = rcs::verifier::product::fingerprint_degree(&program, &statement);
    assert_eq!(degree, 15);
    assert!(degree <= 1u128 << (3 + rcs::transcript::grinding_bits(degree)));
    entry.left.clear();
    program.components.push(entry);
    statement.counts.push(0);
    rcs::Verifier::new(&program, rcs::Digest([0; 32]))
        .unwrap()
        .layout(&statement)
        .unwrap();
    assert_eq!(
        rcs::verifier::product::fingerprint_degree(&program, &statement),
        degree
    );
    for version in [3, 5, 6] {
        program.version = version;
        assert!(program.validate().is_err());
    }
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
        relation: Default::default(),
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
                        WordSource::Affine(vec![
                            AffineBit {
                                constant: true,
                                terms: vec![63, 64, 72],
                            },
                            AffineBit {
                                constant: false,
                                terms: vec![0, 127, 0],
                            },
                        ]),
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
    let layout = rcs::Verifier::new(&program, rcs::Digest([0; 32]))
        .unwrap()
        .layout(&statement)
        .unwrap();
    assert_eq!(layout.operation_vars(), 10);
    for b in layout.product.blocks.iter().flatten() {
        assert_eq!(b.offset % (1 << b.variables()), 0);
    }
    let point = (0..layout.operation_vars())
        .map(|i| rcs::E::new(7 * i as u64 + 3, 13 * i as u64 + 1))
        .collect::<Vec<_>>();
    let gamma = vec![rcs::E::new(11, 3), rcs::E::new(17, 5), rcs::E::new(23, 9)];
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
                        * rcs::E::sum(
                            tuple
                                .iter()
                                .zip(&gamma)
                                .map(|(source, &g)| g * rcs::E::new(source.evaluate(words), 0)),
                        );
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
    let form = rcs::verifier::linear::selection_form(
        &program,
        &statement.counts,
        &layout,
        &claims,
        lambda,
        ONE,
        |v| rcs::E::new(v, 0),
    );
    let mut actual = ZERO;
    for (c, instances) in witness.iter().enumerate() {
        for (i, words) in instances.iter().enumerate() {
            for (j, &word) in words.iter().enumerate() {
                for bit in 0..64 {
                    if word >> bit & 1 == 1 {
                        actual += form.weights[c][64 * j + bit] * form.instances[c].at(i, ONE);
                    }
                }
            }
        }
    }
    assert_eq!(actual, form.value);
}
