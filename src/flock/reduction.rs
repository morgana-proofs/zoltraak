//! Batch bit-slice claims, then ring-switch directly on the compact PCS layout.
//!
//! A claim's public functional factors into word and instance weights in each
//! component. The support of the compact stack is public and zero padded.
use super::arithmetic::dot;
use crate::claims::{EvaluationClaim, SliceClaim};
#[cfg(test)]
use crate::description::LocalRelation;
use crate::description::{Layout, WordSource, instance_blocks};
#[cfg(test)]
use crate::transcript::eq_index;
use crate::transcript::{ONE, ProofTranscript, ZERO, eq_kernel, grinding_bits};
use crate::{E, Program, Result, Statement};

#[derive(Clone)]
pub(crate) struct WordClaim {
    pub words: Vec<Vec<E>>,
    pub instances: Vec<Vec<E>>,
    pub slices: [E; 64],
    pub row_point: Option<RowPoint>,
}

#[derive(Clone)]
pub(crate) struct RowPoint {
    pub point: Vec<E>,
    pub starts: Vec<usize>,
}

/// RCS ports touch only these words, for every component. Local-check auxiliary
/// words remain authenticated by Flock. This public mask depends only on ports.
pub(crate) fn port_mask(program: &Program) -> Vec<Vec<bool>> {
    program
        .components
        .iter()
        .map(|c| {
            let mut mask = vec![false; c.witness_words as usize];
            for source in c.left.iter().chain(&c.right).flatten() {
                match source {
                    WordSource::Witness(w) => mask[*w as usize] = true,
                    WordSource::Affine(bits) => {
                        for bit in bits {
                            for &b in &bit.terms {
                                mask[b as usize / 64] = true;
                            }
                        }
                    }
                    WordSource::Constant(_) => {}
                }
            }
            mask
        })
        .collect()
}

/// The RCS-only oracle numbers the retained words densely. This coordinate
/// map is public; the final compact weight translates it back to PCS addresses.
pub(crate) struct PortLayout {
    #[cfg(feature = "prover")]
    pub words: Vec<Vec<usize>>,
    pub inverse: Vec<Vec<usize>>,
    pub layout: Layout,
}
impl PortLayout {
    pub fn new(program: &Program, layout: &Layout) -> Self {
        let words = port_mask(program)
            .into_iter()
            .map(|m| {
                let mut words = m
                    .iter()
                    .enumerate()
                    .filter_map(|(w, &keep)| keep.then_some(w))
                    .collect::<Vec<_>>();
                // Even an unused component has a well-defined local oracle; retaining
                // its first actual word avoids a special empty-coordinate case.
                if words.is_empty() {
                    words.push(0);
                }
                words
            })
            .collect::<Vec<_>>();
        let inverse = program
            .components
            .iter()
            .zip(&words)
            .map(|(c, words)| {
                let mut map = vec![usize::MAX; c.witness_words as usize];
                for (rank, &word) in words.iter().enumerate() {
                    map[word] = rank;
                }
                map
            })
            .collect();
        let mut layout = layout.clone();
        layout.x = 6 + crate::description::ceil_log(words.iter().map(Vec::len).max().unwrap());
        Self {
            #[cfg(feature = "prover")]
            words,
            inverse,
            layout,
        }
    }
}

pub(crate) fn rcs_claim(
    program: &Program,
    statement: &Statement,
    ports: &PortLayout,
    claim: SliceClaim,
) -> WordClaim {
    let (x, yz) = claim.point.split_at(ports.layout.x - 6);
    let (y, z) = yz.split_at(ports.layout.y);
    let (word, instance, component) = (eq_kernel(x), eq_kernel(y), eq_kernel(z));
    WordClaim {
        words: program
            .components
            .iter()
            .enumerate()
            .map(|(c, comp)| {
                (0..comp.witness_words as usize)
                    .map(|w| {
                        let rank = ports.inverse[c][w];
                        if rank == usize::MAX {
                            ZERO
                        } else {
                            component[c] * word[rank]
                        }
                    })
                    .collect()
            })
            .collect(),
        instances: statement
            .counts
            .iter()
            .map(|&n| instance[..n as usize].to_vec())
            .collect(),
        slices: claim.values,
        row_point: Some(RowPoint {
            point: y.to_vec(),
            starts: vec![0; program.components.len()],
        }),
    }
}

fn batch(claims: &mut [WordClaim], lambda: E) -> [E; 64] {
    let mut scale = ONE;
    let mut slices = [ZERO; 64];
    for claim in claims {
        for (out, &s) in slices.iter_mut().zip(&claim.slices) {
            *out += scale * s;
        }
        for row in &mut claim.words {
            for w in row {
                *w *= scale;
            }
        }
        scale *= lambda;
    }
    slices
}

/// Evaluate the compact public weight after ring switching without scanning the
/// rectangular trace. Frobenius preserves each word/instance factorization.
fn weight_at(
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    claims: &mut [WordClaim],
    point: &[E],
    coefficients: &[E],
) -> E {
    let mut blocks = Vec::new();
    for (c, comp) in program.components.iter().enumerate() {
        let count = statement.counts[c] as usize;
        if count == 0 {
            continue;
        }
        for b in instance_blocks(comp.witness_words as usize) {
            let base = layout.offsets[c] + b.start * count;
            let n = b.count();
            let shift = base % n;
            let low = eq_kernel(&point[..b.variables]);
            for carry in 0..=usize::from(shift != 0) {
                let word_eq = (0..n)
                    .map(|w| {
                        if (w + shift) / n == carry {
                            low[(w + shift) % n]
                        } else {
                            ZERO
                        }
                    })
                    .collect::<Vec<_>>();
                let offset = (base >> b.variables) + carry;
                let instance_eq =
                    super::arithmetic::equality_range(&point[b.variables..], offset, count);
                blocks.push((c, b, word_eq, instance_eq));
            }
        }
    }
    let mut result = ZERO;
    for (j, &coefficient) in coefficients.iter().enumerate() {
        let rows = claims
            .iter()
            .map(|c| {
                c.row_point
                    .as_ref()
                    .map(|r| super::arithmetic::equality_table(&r.point))
            })
            .collect::<Vec<_>>();
        let mut value = ZERO;
        for (c, b, word_eq, instance_eq) in &blocks {
            for (claim, table) in claims.iter().zip(&rows) {
                let w = dot(word_eq, &claim.words[*c][b.start..b.start + b.count()]);
                let instance = if let Some(table) = table {
                    let start = claim.row_point.as_ref().unwrap().starts[*c];
                    &table[start..start + statement.counts[*c] as usize]
                } else {
                    &claim.instances[*c]
                };
                let i = dot(instance_eq, instance);
                value += w * i;
            }
        }
        result += coefficient * value;
        if j + 1 < coefficients.len() {
            for claim in claims.iter_mut() {
                for row in &mut claim.words {
                    super::arithmetic::square_slice(row);
                }
                if let Some(row) = &mut claim.row_point {
                    super::arithmetic::square_slice(&mut row.point);
                } else {
                    for row in &mut claim.instances {
                        super::arithmetic::square_slice(row);
                    }
                }
            }
        }
    }
    result
}

pub(crate) fn verify(
    transcript: &mut ProofTranscript,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    mut claims: Vec<WordClaim>,
) -> Result<EvaluationClaim> {
    let _span = crate::verifier::profile::span!("Verify compact ring switch");
    transcript.grind_check(grinding_bits(claims.len().saturating_sub(1) as u128))?;
    let slices = batch(&mut claims, transcript.sample());
    transcript.grind_check(leanvm_verifier::BATCH_GRINDING_BITS)?;
    let challenges = transcript.samples(16);
    let (f, g) = challenges.split_at(8);
    let target = leanvm_verifier::ring_switch::ring_target(&slices, f, g);
    let coefficients = leanvm_verifier::ring_switch::ring_coefficients(f, g);
    let terminal = crate::verifier::sumcheck::verify(transcript, target, layout.stack_log, 2)?;
    let value = transcript.next_scalar()?;
    let weight = weight_at(
        program,
        statement,
        layout,
        &mut claims,
        &terminal.point,
        &coefficients,
    );
    crate::error::require(terminal.value == value * weight, "compact ring switch")?;
    Ok(EvaluationClaim {
        point: terminal.point,
        value,
    })
}

#[cfg(feature = "prover")]
pub(crate) fn prove(
    ps: &mut crate::prover::ProverState,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    stack: &[primitives::field::F64],
    mut claims: Vec<WordClaim>,
) -> EvaluationClaim {
    use crate::kernels::ring_map::{RingFold, apply_map, coordinate_basis};
    use crate::prover::padded::{PaddedPolynomial, Prefix};
    use crate::prover::sumcheck::{Weight, prove_product};
    use crate::prover::{native, scalar};
    use primitives::field::F128;
    let challenges: [F128; 16] = tracing::info_span!("Witness ring switch").in_scope(|| {
        ps.grind(grinding_bits(claims.len().saturating_sub(1) as u128));
        let _slices = batch(&mut claims, scalar(ps.sample()));
        ps.grind(leanvm_verifier::BATCH_GRINDING_BITS);
        std::array::from_fn(|_| ps.sample())
    });
    let preparation = tracing::info_span!("Jagged").entered();
    let fold = RingFold::new(&std::array::from_fn(|b| {
        apply_map(coordinate_basis(b), &challenges)
    }));
    let mut weights = vec![F128::ZERO; layout.words];
    for (c, comp) in program.components.iter().enumerate() {
        let count = statement.counts[c] as usize;
        if count == 0 {
            continue;
        }
        let mut scratch = vec![F128::ZERO; count];
        for block in instance_blocks(comp.witness_words as usize) {
            let width = block.count();
            let base = layout.offsets[c] + block.start * count;
            for claim in &claims {
                let word = claim.words[c][block.start..block.start + width]
                    .iter()
                    .copied()
                    .map(native)
                    .collect::<Vec<_>>();
                let live = word.iter().filter(|&&w| w != F128::ZERO).count();
                if live == 0 {
                    continue;
                }
                let instance = claim.instances[c]
                    .iter()
                    .copied()
                    .map(native)
                    .collect::<Vec<_>>();
                if live * 4 < width {
                    for (w, &scale) in word.iter().enumerate().filter(|(_, s)| **s != F128::ZERO) {
                        scratch.fill(F128::ZERO);
                        fold.fold_products(&instance, scale, &mut scratch);
                        for (row, &v) in weights[base..base + width * count]
                            .chunks_exact_mut(width)
                            .zip(&scratch)
                        {
                            row[w] += v;
                        }
                    }
                } else {
                    for (row, &scale) in weights[base..base + width * count]
                        .chunks_exact_mut(width)
                        .zip(&instance)
                    {
                        fold.fold_products(&word, scale, row);
                    }
                }
            }
        }
    }
    let witness = PaddedPolynomial::from_words(layout.stack_log, [(0, &stack[..layout.words])]);
    drop(preparation);
    struct CompactWeight(Prefix);
    impl Weight for CompactWeight {
        fn at(&self, i: usize) -> F128 {
            self.0.at(i)
        }
        fn fill(&self, i: usize, out: &mut [F128]) {
            self.0.fill(i, out)
        }
        fn bind(&mut self, r: F128) {
            self.0.bind(r)
        }
    }
    let _span = tracing::info_span!("Witness ring switch").entered();
    let mut witness = witness;
    let mut weight = CompactWeight(Prefix::from_vec(weights));
    let (point, value) = prove_product(ps, &mut witness, &mut weight);
    ps.add_scalar(value);
    EvaluationClaim {
        point: point.into_iter().map(scalar).collect(),
        value: scalar(value),
    }
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use crate::compiler::ComponentBuilder;
    use crate::description::ProgramLayout;
    use crate::kernels::ring_map::apply_map;
    use crate::prover::{ProverState, native, scalar};
    use primitives::field::{F64, F128};
    fn setup() -> (Program, Statement, Layout) {
        let mut program = Program {
            version: crate::PROTOCOL_VERSION,
            entry: 0,
            components: [0, 2, 4, 6]
                .map(|w| ComponentBuilder::new(0, w).finish().component)
                .to_vec(),
        };
        for c in &mut program.components {
            c.left.clear();
            c.right.clear();
        }
        program.components[0].right = vec![vec![WordSource::Constant(0); 2]];
        let statement = Statement {
            counts: vec![1, 3, 5, 9],
            public_input: vec![],
            initial_ram: vec![],
            final_ram: vec![],
            read_once: vec![],
            log_inv_rate: 1,
        };
        let layout = ProgramLayout::new(&program)
            .unwrap()
            .layout(&statement)
            .unwrap();
        (program, statement, layout)
    }
    fn field(i: usize) -> E {
        E::new(
            (i as u64 + 17).wrapping_mul(0x9e3779b97f4a7c15),
            (i as u64 + 3).wrapping_mul(0x123456789abcdef),
        )
    }
    fn address(
        layout: &Layout,
        program: &Program,
        statement: &Statement,
        c: usize,
        i: usize,
        w: usize,
    ) -> usize {
        let width = program.components[c].witness_words as usize;
        let mut start = 0;
        while start < width {
            let len = 1usize << ((width - start).ilog2());
            if w < start + len {
                return layout.offsets[c] + start * statement.counts[c] as usize + i * len + w
                    - start;
            }
            start += len;
        }
        panic!("word outside component")
    }

    fn claims(
        program: &Program,
        statement: &Statement,
        stack: &[F64],
        layout: &Layout,
    ) -> Vec<WordClaim> {
        (0..3)
            .map(|k| {
                let mut claim = WordClaim {
                    words: program
                        .components
                        .iter()
                        .enumerate()
                        .map(|(c, comp)| {
                            (0..comp.witness_words as usize)
                                .map(|w| field(k * 101 + c * 17 + w))
                                .collect()
                        })
                        .collect(),
                    instances: statement
                        .counts
                        .iter()
                        .enumerate()
                        .map(|(c, &n)| {
                            (0..n as usize)
                                .map(|i| field(k * 211 + c * 31 + i))
                                .collect()
                        })
                        .collect(),
                    slices: [ZERO; 64],
                    row_point: None,
                };
                for (c, comp) in program.components.iter().enumerate() {
                    for i in 0..statement.counts[c] as usize {
                        for w in 0..comp.witness_words as usize {
                            let at = address(layout, program, statement, c, i, w);
                            let scale = claim.words[c][w] * claim.instances[c][i];
                            for bit in 0..64 {
                                if stack[at].0 >> bit & 1 == 1 {
                                    claim.slices[bit] += scale;
                                }
                            }
                        }
                    }
                }
                claim
            })
            .collect()
    }
    #[test]
    fn shared_instance_points_match_dense_frobenius_tables() {
        let (program, statement, layout) = setup();
        let stack = (0..layout.words)
            .map(|i| F64(field(i).c0))
            .collect::<Vec<_>>();
        let mut cs = claims(&program, &statement, &stack, &layout);
        for (k, claim) in cs.iter_mut().enumerate() {
            let point = (0..6).map(|i| field(500 + 17 * k + i)).collect::<Vec<_>>();
            let starts = vec![0, 1, 7, 19];
            for (c, row) in claim.instances.iter_mut().enumerate() {
                for (i, v) in row.iter_mut().enumerate() {
                    *v = eq_index(&point, starts[c] + i);
                }
            }
            claim.row_point = Some(RowPoint { point, starts });
        }
        batch(&mut cs, field(600));
        let mut dense = cs.clone();
        for c in &mut dense {
            c.row_point = None;
        }
        let point = (0..layout.stack_log)
            .map(|i| field(700 + i))
            .collect::<Vec<_>>();
        let challenges = (0..16).map(|i| field(800 + i)).collect::<Vec<_>>();
        let coefficients =
            leanvm_verifier::ring_switch::ring_coefficients(&challenges[..8], &challenges[8..]);
        assert_eq!(
            weight_at(
                &program,
                &statement,
                &layout,
                &mut cs,
                &point,
                &coefficients
            ),
            weight_at(
                &program,
                &statement,
                &layout,
                &mut dense,
                &point,
                &coefficients
            )
        );
    }

    #[test]
    fn rcs_port_oracle_renumbers_sparse_native_words_and_preserves_slices() {
        let (mut program, statement, _) = setup();
        let c = &mut program.components[2];
        c.relation = LocalRelation::KeccakF1600;
        c.witness_words = 671;
        c.initial.clear();
        c.layers.clear();
        c.residual.clear();
        c.left = vec![vec![
            WordSource::Witness(0),
            WordSource::Witness(32),
            WordSource::Affine(
                (0..64)
                    .map(|b| {
                        if b == 37 {
                            crate::description::AffineBit::wire(665 * 64 + 37)
                        } else {
                            crate::description::AffineBit::default()
                        }
                    })
                    .collect(),
            ),
        ]];
        c.right = c.left.clone();
        let layout = ProgramLayout::new(&program)
            .unwrap()
            .layout(&statement)
            .unwrap();
        let ports = PortLayout::new(&program, &layout);
        assert_eq!(ports.words[2], [0, 32, 665]);
        assert_eq!(ports.inverse[2][665], 2);
        assert_eq!(ports.inverse[2][64], usize::MAX);
        for c in 0..2 {
            let expected = program.components[c]
                .left
                .iter()
                .chain(&program.components[c].right)
                .flatten()
                .filter_map(|s| {
                    if let WordSource::Witness(w) = s {
                        Some(*w as usize)
                    } else {
                        None
                    }
                })
                .collect::<std::collections::BTreeSet<_>>();
            for (word, &rank) in ports.inverse[c].iter().enumerate() {
                // setup's control components use whole-word ports only.
                assert_eq!(
                    rank != usize::MAX,
                    expected.contains(&word) || expected.is_empty() && word == 0
                );
            }
        }
        assert!(ports.layout.x < layout.x);
        let point = (0..ports.layout.word_vars())
            .map(|i| field(710 + i))
            .collect::<Vec<_>>();
        let words = (0..ports.layout.x - 6)
            .map(|i| point[i])
            .collect::<Vec<_>>();
        let instances = &point[words.len()..words.len() + layout.y];
        let components = &point[words.len() + layout.y..];
        let mut expected = [ZERO; 64];
        for (c, comp) in program.components.iter().enumerate() {
            for i in 0..statement.counts[c] as usize {
                for (rank, &word) in ports.words[c].iter().enumerate() {
                    let value = field(997 * c + 17 * i + word).c0;
                    let scale =
                        eq_index(&words, rank) * eq_index(instances, i) * eq_index(components, c);
                    for b in 0..64 {
                        if value >> b & 1 == 1 {
                            expected[b] += scale;
                        }
                    }
                }
                assert!(comp.witness_words > 0);
            }
        }
        let claim = rcs_claim(
            &program,
            &statement,
            &ports,
            SliceClaim {
                point,
                values: expected,
            },
        );
        let mut actual = [ZERO; 64];
        for (c, comp) in program.components.iter().enumerate() {
            for i in 0..statement.counts[c] as usize {
                for word in 0..comp.witness_words as usize {
                    let value = field(997 * c + 17 * i + word).c0;
                    let scale = claim.words[c][word] * claim.instances[c][i];
                    for b in 0..64 {
                        if value >> b & 1 == 1 {
                            actual[b] += scale;
                        }
                    }
                }
            }
        }
        assert_eq!(claim.slices, actual);
    }

    #[test]
    fn compact_frobenius_weight_matches_dense_at_unaligned_offsets() {
        let (program, statement, layout) = setup();
        let stack = (0..layout.words)
            .map(|i| F64(field(i).c0))
            .collect::<Vec<_>>();
        let ch: [F128; 16] = std::array::from_fn(|i| native(field(900 + i)));
        let e = ch.map(scalar);
        let coefficients = leanvm_verifier::ring_switch::ring_coefficients(&e[..8], &e[8..]);
        for boolean in [false, true] {
            let point = (0..layout.stack_log)
                .map(|i| {
                    if boolean {
                        if i % 3 == 0 { ONE } else { ZERO }
                    } else {
                        field(700 + i)
                    }
                })
                .collect::<Vec<_>>();
            let mut cs = claims(&program, &statement, &stack, &layout);
            batch(&mut cs, field(600));
            let mut expected = ZERO;
            for (c, comp) in program.components.iter().enumerate() {
                for i in 0..statement.counts[c] as usize {
                    for w in 0..comp.witness_words as usize {
                        let at = address(&layout, &program, &statement, c, i, w);
                        let h = cs
                            .iter()
                            .fold(ZERO, |sum, cl| sum + cl.words[c][w] * cl.instances[c][i]);
                        expected += eq_index(&point, at) * scalar(apply_map(native(h), &ch));
                    }
                }
            }
            assert_eq!(
                weight_at(
                    &program,
                    &statement,
                    &layout,
                    &mut cs,
                    &point,
                    &coefficients
                ),
                expected
            );
        }
    }
    #[test]
    fn compact_reduction_authenticates_slices_and_returns_original_pcs_oracle() {
        let (program, statement, layout) = setup();
        let stack = (0..layout.words)
            .map(|i| F64(field(i).c0))
            .collect::<Vec<_>>();
        let label = b"compact-ring-reference";
        let mut ps = ProverState::from_label(label);
        let dense = prove(
            &mut ps,
            &program,
            &statement,
            &layout,
            &stack,
            claims(&program, &statement, &stack, &layout),
        );
        let proof = ps.into_proof();
        let read = || {
            ProofTranscript::new(
                &proof,
                crate::Digest(keccak256::hash(label)),
                crate::Digest([0; 32]),
                true,
            )
        };
        let mut transcript = read();
        let verified = verify(
            &mut transcript,
            &program,
            &statement,
            &layout,
            claims(&program, &statement, &stack, &layout),
        )
        .unwrap();
        transcript.finish().unwrap();
        assert_eq!(dense, verified);
        let expected: F128 = stack
            .iter()
            .enumerate()
            .map(|(i, &w)| F128::from(w) * native(eq_index(&dense.point, i)))
            .sum();
        assert_eq!(native(dense.value), expected);
        let mut forged = claims(&program, &statement, &stack, &layout);
        forged[1].slices[37] += ONE;
        assert!(verify(&mut read(), &program, &statement, &layout, forged).is_err());
    }
}
