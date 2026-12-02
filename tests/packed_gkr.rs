#![cfg(all(feature = "prover", not(feature = "flock")))]

const DOMAIN: rcs::Digest = rcs::Digest([3; 32]);

use primitives::{field::F128, multilinear::eq_table};
use rcs::description::{AffineBit, Layer, Layout};
use rcs::prover::{Execution, ProverState, witness::DenseWitness};
use rcs::transcript::ProofTranscript;
use rcs::{Component, Digest, E, Program, Statement};

#[test]
fn affine_view_quad_kernel_matches_materialized_reference_at_partial_widths() {
    use donor::__generic::{PowerField, get, set};
    let field = PowerField::new(F128::new(91, 73)).unwrap();
    let sequence = |n: usize, salt: u64| {
        (0..n)
            .map(|i| {
                (i as u64 + salt)
                    .wrapping_mul(0xd1342543de82ef95)
                    .rotate_left((i % 63) as u32)
            })
            .collect::<Vec<_>>()
    };
    for width in [1, 7, 16, 17, 64, 65] {
        let pool = 3 * width;
        let rows: [Vec<u64>; 4] = std::array::from_fn(|i| sequence(2 * pool, 97 * i as u64 + 1));
        let weights = sequence(2 * width, 11);
        let constant = sequence(2 * width, 19);
        let linear = sequence(2 * width, 31);
        let split = field.split_row(&weights, width);
        let mut large_weights = vec![0u64; 2 * pool];
        let mut large_constant = vec![0u64; 2 * pool];
        for j in 0..width {
            set(&mut large_weights, pool, j, &get(&weights, width, j));
            set(&mut large_constant, pool, j, &get(&constant, width, j));
            set(
                &mut large_constant,
                pool,
                2 * width + j,
                &get(&linear, width, j),
            );
        }
        let large_split = field.split_row(&large_weights, pool);
        let extra = (0..width)
            .map(|j| (2 * width + j, get(&linear, width, j)))
            .collect::<Vec<_>>();
        for flags in [[false, false], [true, false], [false, true], [true, true]] {
            let materialized: [Vec<u64>; 4] = rows.each_ref().map(|row| {
                let mask = get(row, pool, 0);
                let mut out = row.clone();
                for (side, flag) in flags.into_iter().enumerate() {
                    if flag {
                        for j in 0..width {
                            let x = get(row, pool, side * width + j);
                            set(
                                &mut out,
                                pool,
                                side * width + j,
                                &std::array::from_fn(|k| x[k] ^ mask[k]),
                            );
                        }
                    }
                }
                out
            });
            let expected = field.quad_sums(
                &large_split,
                &large_constant,
                materialized.each_ref().map(|r| &r[..]),
                pool,
                width,
                &[(0, width), (0, 2 * width), (0, 2 * width)],
            );
            let got = field.__quad_sums_views(
                &split,
                &constant,
                rows.each_ref().map(|r| &r[..]),
                pool,
                width,
                &[(width, [0, width], flags)],
                &extra,
            );
            assert_eq!(got, expected, "width={width}, flags={flags:?}");
        }
    }
}

#[test]
fn generic_paths_cycles_and_fanout_bind_arbitrary_affine_operands() {
    parallel::set_num_threads(1);
    let mut components = Vec::new();
    let mut counts = Vec::new();
    for n in 1..=8usize {
        for path in [false, true] {
            if path && n == 1 {
                continue;
            }
            let gates = if path { n - 1 } else { n };
            let permutation = (0..n).map(|i| (n - 1 - i) * 3 + 2).collect::<Vec<_>>();
            let mut layer = Layer {
                left: Vec::new(),
                right: Vec::new(),
                add: Vec::new(),
            };
            for gate in (0..gates).rev() {
                let mut a = AffineBit::wire(permutation[gate] as u32)
                    .xor(AffineBit::constant(gate % 2 == 0));
                let mut b = AffineBit::wire(permutation[(gate + 1) % n] as u32)
                    .xor(AffineBit::constant(gate % 3 == 0));
                if gate % 2 == 1 {
                    std::mem::swap(&mut a, &mut b);
                }
                layer.left.push(a);
                layer.right.push(b);
                layer.add.push(AffineBit {
                    constant: gate % 3 == 1,
                    terms: vec![(17 + 3 * gate) as u32, (41 + 2 * gate) as u32],
                });
            }
            components.push(Component {
                relation: Default::default(),
                witness_words: 2,
                initial: (0..64).map(AffineBit::wire).collect(),
                residual: (0..gates)
                    .map(|i| {
                        AffineBit::wire(i as u32).xor(AffineBit::wire((gates + 64 + i) as u32))
                    })
                    .collect(),
                layers: vec![layer],
                left: Vec::new(),
                right: Vec::new(),
            });
            counts.push(if path {
                3
            } else {
                [1, 2, 3, 7, 17, 257, 511, 513][n - 1]
            });
        }
    }
    // A degree-eight component also exercises the general cofactor path in the same proof.
    components.push(Component {
        relation: Default::default(),
        witness_words: 2,
        initial: (0..64).map(AffineBit::wire).collect(),
        residual: (0..8)
            .map(|i| AffineBit::wire(i).xor(AffineBit::wire(8 + 64 + i)))
            .collect(),
        layers: vec![Layer {
            left: vec![AffineBit::wire(0).xor(AffineBit::constant(true)); 8],
            right: (1..=8).map(AffineBit::wire).collect(),
            add: (24..32).map(AffineBit::wire).collect(),
        }],
        left: Vec::new(),
        right: Vec::new(),
    });
    counts.push(33);
    components[0]
        .right
        .push(vec![rcs::description::WordSource::Constant(0); 2]);
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components,
    };
    let statement = Statement {
        counts,
        public_input: Vec::new(),
        initial_ram: Vec::new(),
        final_ram: Vec::new(),
        read_once: Vec::new(),
        log_inv_rate: 1,
    };
    let compiled = rcs::prover::CompiledProgram::new(&program, DOMAIN);
    let verifier = rcs::Verifier::new(&program, DOMAIN).unwrap();
    let mut execution = Execution::new(&compiled);
    let mut last = None;
    for (c, component) in program.components.iter().enumerate() {
        let layer = &component.layers[0];
        let indices = execution.spawn_batch(c, statement.counts[c] as usize, |i| {
            let input = (i as u64 + 3)
                .wrapping_mul(0x9e3779b97f4a7c15)
                .rotate_left((c * 7) as u32);
            let bit = |row: &AffineBit| {
                row.terms
                    .iter()
                    .fold(row.constant, |v, &j| v ^ (input >> j & 1 != 0))
            };
            let expected = (0..layer.left.len()).fold(0u64, |out, j| {
                out | (u64::from((bit(&layer.left[j]) & bit(&layer.right[j])) ^ bit(&layer.add[j]))
                    << j)
            });
            DenseWitness::new(vec![input, expected])
        });
        if statement.counts[c] == 511 {
            last = Some(rcs::prover::witness::Instance {
                component: c,
                index: indices.end - 1,
            });
        }
    }
    let proof = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    verifier.verify(&statement, &proof).unwrap();
    execution
        .witness_mut::<DenseWitness>(last.unwrap())
        .words_mut()[1]
        .0 ^= 1;
    let proof = rcs::prover::prove(&program, &statement, &mut execution).unwrap();
    assert!(verifier.verify(&statement, &proof).is_err());
}

fn ceil_log(n: usize) -> usize {
    n.next_power_of_two().ilog2() as usize
}

fn component(words: u32, width: usize, depth: usize) -> Component {
    let mut input_width = words as usize * 64;
    let layers = (0..depth)
        .map(|layer| {
            let last = layer + 1 == depth;
            let left = (0..width)
                .map(|j| {
                    AffineBit::wire((j % input_width) as u32).xor(AffineBit::constant(j % 3 == 0))
                })
                .collect::<Vec<_>>();
            let right = left
                .iter()
                .enumerate()
                .map(|(j, a)| {
                    if last {
                        a.clone().xor(AffineBit::constant(true))
                    } else {
                        AffineBit::wire(((j + 7) % input_width) as u32)
                    }
                })
                .collect();
            let add = (0..width)
                .map(|j| {
                    if last {
                        AffineBit::default()
                    } else {
                        AffineBit::wire(((j + 11) % input_width) as u32)
                            .xor(AffineBit::constant(true))
                    }
                })
                .collect();
            input_width = width;
            Layer { left, right, add }
        })
        .collect();
    Component {
        relation: Default::default(),
        witness_words: words,
        initial: (0..words * 64)
            .map(|j| AffineBit::wire((j + 5) % (words * 64)).xor(AffineBit::constant(true)))
            .collect(),
        residual: (0..width as u32).map(AffineBit::wire).collect(),
        layers,
        left: vec![],
        right: vec![],
    }
}

#[test]
fn partial_blocks_empty_components_and_fused_tail_match_the_input_oracle() {
    parallel::set_num_threads(1);
    let program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![
            component(1, 17, 1),
            component(2, 65, 2),
            component(3, 130, 3),
        ],
    };
    program.validate().unwrap();
    // Odd wire widths, unequal depths, zero components, and both parities of the fused tail.
    for counts in [[0, 0, 0], [0, 1, 17], [31, 65, 513], [1025, 0, 2049]] {
        let mut execution = Execution::new(&rcs::prover::CompiledProgram::new(&program, DOMAIN));
        let mut data = Vec::new();
        let mut offsets = Vec::new();
        let mut words = 0;
        for (c, (&count, component)) in counts.iter().zip(&program.components).enumerate() {
            offsets.push(words);
            let instances = (0..count)
                .map(|i| {
                    (0..component.witness_words)
                        .map(|j| {
                            (i as u64 + 1)
                                .wrapping_mul(0x9e3779b97f4a7c15)
                                .rotate_left(j * 11 + c as u32)
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            for instance in &instances {
                execution.spawn(c, DenseWitness::new(instance.clone()));
            }
            words += component.witness_words as usize * count as usize;
            data.push(instances);
        }
        for extra_padding in [0, 3] {
            let layout = Layout {
                x: 8,
                y: ceil_log(*counts.iter().max().unwrap() as usize) + extra_padding,
                z: 2 + extra_padding,
                product: Default::default(),
                depth: 3,
                tuple_words: 2,
                words,
                offsets: offsets.clone(),
                keccak: vec![],
                gkr: rcs::gkr_layout::GkrLayout::new(&program, &counts),
                stack_log: ceil_log(words).max(leanvm_verifier::MIN_STACKED_LOG),
            };
            let statement = Statement {
                counts: counts.to_vec(),
                public_input: vec![],
                initial_ram: vec![],
                final_ram: vec![],
                read_once: vec![],
                log_inv_rate: 1,
            };
            let label = b"packed-boundary-test";
            let mut writer = ProverState::from_label(label);
            let expected =
                rcs::prover::gkr::prove(&mut writer, &program, &statement, &layout, &mut execution);
            let proof = writer.into_proof();
            let mut reader = ProofTranscript::new(
                &proof,
                Digest(keccak256::hash(label)),
                Digest([0; 32]),
                true,
            );
            let claim = rcs::verifier::gkr::verify(
                &mut reader,
                &program,
                &statement,
                &layout,
                &rcs::verifier::coefficients::PreparedBoundaryMaps::new(&program),
            )
            .unwrap();
            reader.finish().unwrap();
            assert_eq!(claim.point, expected.point);
            assert_eq!(claim.values, expected.values);

            // Authenticate against the original instance-major words, independently of packed storage.
            let point = claim
                .point
                .iter()
                .map(|x| F128::new(x.c0, x.c1))
                .collect::<Vec<_>>();
            let word_vars = layout.x - 6;
            let instance_vars = layout.y;
            let x = eq_table(&point[..word_vars]);
            let y = eq_table(&point[word_vars..word_vars + instance_vars]);
            let z = eq_table(&point[word_vars + instance_vars..]);
            let mut values = [F128::ZERO; 64];
            for (c, instances) in data.iter().enumerate() {
                for (i, instance) in instances.iter().enumerate() {
                    for (j, &word) in instance.iter().enumerate() {
                        let weight = x[j] * y[i] * z[c];
                        for (b, value) in values.iter_mut().enumerate() {
                            if word >> b & 1 == 1 {
                                *value += weight;
                            }
                        }
                    }
                }
            }
            assert_eq!(claim.values, values.map(|x| E::new(x.c0, x.c1)));
        }
    }
}

#[test]
fn affine_boundaries_and_linear_only_layers_share_the_committed_witness() {
    parallel::set_num_threads(1);
    let mut components = Vec::new();
    for (words, width, depth) in [(1, 17, 1), (2, 65, 2), (3, 130, 3)] {
        let initial = (0..width)
            .map(|j| {
                AffineBit::wire((j % (64 * words)) as u32).xor(AffineBit::constant(j % 2 == 0))
            })
            .collect::<Vec<_>>();
        components.push(Component {
            relation: Default::default(),
            witness_words: words as u32,
            initial: initial.clone(),
            layers: (0..depth)
                .map(|_| Layer {
                    left: vec![AffineBit::default(); width],
                    right: vec![AffineBit::default(); width],
                    add: (0..width as u32).map(AffineBit::wire).collect(),
                })
                .collect(),
            residual: initial
                .into_iter()
                .enumerate()
                .map(|(j, row)| AffineBit {
                    constant: row.constant,
                    terms: std::iter::once(j as u32)
                        .chain(row.terms.into_iter().map(|i| i + width as u32))
                        .collect(),
                })
                .collect(),
            left: vec![],
            right: vec![],
        });
    }
    let mut program = Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components,
    };
    program.validate().unwrap();
    let counts = vec![0, 1, 513];
    let mut execution = Execution::new(&rcs::prover::CompiledProgram::new(&program, DOMAIN));
    for (c, &count) in counts.iter().enumerate() {
        for i in 0..count {
            execution.spawn(
                c,
                DenseWitness::new(
                    (0..c + 1)
                        .map(|j| {
                            (i as u64 + 1)
                                .wrapping_mul(0x9e3779b97f4a7c15)
                                .rotate_left(j as u32)
                        })
                        .collect(),
                ),
            );
        }
    }
    let statement = Statement {
        counts,
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let layout = Layout {
        x: 8,
        y: 12,
        z: 4,
        product: Default::default(),
        depth: 3,
        tuple_words: 2,
        words: 1541,
        offsets: vec![0, 0, 2],
        keccak: vec![],
        gkr: rcs::gkr_layout::GkrLayout::new(&program, &statement.counts),
        stack_log: 14,
    };
    for valid in [true, false] {
        let mut writer = ProverState::from_label(b"affine-boundaries");
        let opening =
            rcs::prover::gkr::prove(&mut writer, &program, &statement, &layout, &mut execution);
        assert_eq!(opening.point.len(), layout.word_vars());
        let proof = writer.into_proof();
        let mut reader = ProofTranscript::new(
            &proof,
            Digest(keccak256::hash(b"affine-boundaries")),
            Digest([0; 32]),
            true,
        );
        let verified = rcs::verifier::gkr::verify(
            &mut reader,
            &program,
            &statement,
            &layout,
            &rcs::verifier::coefficients::PreparedBoundaryMaps::new(&program),
        );
        if valid {
            verified.unwrap();
            reader.finish().unwrap();
            // Break an affine boundary while leaving the quadratic trace and all witness words alone.
            program.components[1].residual[0].constant ^= true;
        } else {
            assert!(verified.is_err());
        }
    }
}
