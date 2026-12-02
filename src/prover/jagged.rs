//! One packed-word jagged reduction after ring switching has finished.

use super::padded::{PaddedPolynomial, Prefix};
use super::sumcheck::{Weight, prove_product};
use super::{ProverState, native_point, scalar};
use crate::claims::EvaluationClaim;
use crate::description::{Layout, instance_blocks};
use crate::{Program, Statement};
use primitives::field::{F64, F128};

struct PrefixWeight(Prefix);
impl Weight for PrefixWeight {
    fn message_span(&self) -> tracing::Span {
        tracing::info_span!("Jagged sumcheck messages")
    }
    fn witness_fold_span(&self) -> tracing::Span {
        tracing::info_span!("Jagged witness folds")
    }
    fn weight_fold_span(&self) -> tracing::Span {
        tracing::info_span!("Jagged weight folds")
    }
    fn at(&self, index: usize) -> F128 {
        self.0.at(index)
    }
    fn fill(&self, start: usize, out: &mut [F128]) {
        self.0.fill(start, out);
    }
    fn bind(&mut self, r: F128) {
        self.0.bind(r);
    }
}

pub(crate) fn prove(
    ps: &mut ProverState,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    stack: &[F64],
    claim: &EvaluationClaim,
) -> EvaluationClaim {
    let preparation = tracing::info_span!("Jagged preparation").entered();
    let point = native_point(&claim.point);
    let (x, yz) = point.split_at(layout.x - 6);
    let (y, z) = yz.split_at(layout.y);
    let row = super::gkr::eq_prefix(
        x,
        program
            .components
            .iter()
            .map(|c| c.witness_words as usize)
            .max()
            .unwrap(),
    );
    let instances =
        super::gkr::eq_prefix(y, statement.counts.iter().copied().max().unwrap() as usize);
    let components = super::gkr::eq_prefix(z, program.components.len());
    let mut weights = Vec::with_capacity(layout.words + 1);
    weights.resize(layout.words, F128::ZERO);
    for (c, component) in program.components.iter().enumerate() {
        let width = component.witness_words as usize;
        for block in instance_blocks(statement.counts[c] as usize) {
            let count = block.count();
            let start = layout.offsets[c] + block.start * width;
            let instance_weights = &instances[block.start..block.start + count];
            for (out, &w) in weights[start..start + count * width]
                .chunks_exact_mut(count)
                .zip(&row)
            {
                let scale = components[c] * w;
                #[cfg(feature = "flock")]
                {
                    let (bulk, tail) = out.as_chunks_mut::<4>();
                    for (out, weights) in bulk.iter_mut().zip(instance_weights.as_chunks::<4>().0) {
                        *out = primitives::field::mul4(*weights, [scale; 4]);
                    }
                    for (out, &iw) in tail
                        .iter_mut()
                        .zip(&instance_weights[instance_weights.len() / 4 * 4..])
                    {
                        *out = scale * iw;
                    }
                }
                #[cfg(not(feature = "flock"))]
                for (out, &iw) in out.iter_mut().zip(instance_weights) {
                    *out = scale * iw;
                }
            }
        }
    }
    let mut values = Vec::with_capacity(layout.words + 1);
    #[cfg(feature = "flock")]
    {
        values.resize(layout.words, F128::ZERO);
        primitives::field::gf2_64x2::embed_slice(&stack[..layout.words], &mut values);
    }
    #[cfg(not(feature = "flock"))]
    values.extend(stack[..layout.words].iter().copied().map(F128::from));
    let mut witness = PaddedPolynomial::prefix(layout.stack_log, values);
    let mut weights = PrefixWeight(Prefix::from_vec(weights));
    drop(preparation);
    let (point, value) = prove_product(ps, &mut witness, &mut weights);
    ps.add_scalar(value);
    EvaluationClaim {
        point: point.into_iter().map(scalar).collect(),
        value: scalar(value),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::description::{AffineBit, Component, Layer, WordSource};
    use crate::prover::witness::{CompiledProgram, DenseWitness, Execution};
    use crate::transcript::{ONE, ProofTranscript, ZERO, eq_index};
    use crate::{Digest, E};

    #[test]
    fn flattened_dyadic_witness_reduces_the_original_rectangular_claim() {
        let label = b"dyadic-jagged";
        let mut program = Program {
            version: crate::PROTOCOL_VERSION,
            entry: 0,
            components: [1, 3, 5, 7]
                .into_iter()
                .map(|witness_words| Component {
                    relation: Default::default(),
                    witness_words,
                    initial: vec![AffineBit::wire(0)],
                    layers: vec![Layer {
                        left: vec![AffineBit::default()],
                        right: vec![AffineBit::default()],
                        add: vec![AffineBit::default()],
                    }],
                    residual: vec![AffineBit::wire(0)],
                    left: vec![],
                    right: vec![],
                })
                .collect(),
        };
        program.components[0].right = vec![vec![WordSource::Constant(0); 2]];
        let compiled = CompiledProgram::new(&program, Digest([0; 32]));
        for counts in [
            [1, 0, 1, 2],
            [1, 3, 7, 8],
            [1, 13, 0, 17],
            [1, 15, 16, 17],
            [1, 31, 32, 33],
            [1, 511, 512, 513],
        ] {
            let statement = Statement {
                counts: counts.to_vec(),
                public_input: vec![],
                initial_ram: vec![],
                final_ram: vec![],
                read_once: vec![],
                log_inv_rate: 1,
            };
            let layout = compiled.layout(&statement).unwrap();
            let mut execution = Execution::new(&compiled);
            for (c, component) in program.components.iter().enumerate() {
                for i in 0..counts[c] as usize {
                    execution.spawn(
                        c,
                        DenseWitness::new(
                            (0..component.witness_words)
                                .map(|w| {
                                    (i as u64 + 3)
                                        .wrapping_mul(0x9e3779b97f4a7c15)
                                        .rotate_left(11 * w + c as u32)
                                })
                                .collect(),
                        ),
                    );
                }
            }
            execution.check_shape(&program, &statement).unwrap();
            let stack = execution.flatten(&layout);
            assert_eq!(stack.len(), layout.words);
            let point = (0..layout.word_vars())
                .map(|i| E::new(19 * i as u64 + 7, 29 * i as u64 + 11))
                .collect::<Vec<_>>();
            let (x, yz) = point.split_at(layout.x - 6);
            let (y, z) = yz.split_at(layout.y);
            let mut value = ZERO;
            for (c, state) in execution.components.iter().enumerate() {
                for (i, witness) in state.instances.iter().enumerate() {
                    let scale = eq_index(y, i) * eq_index(z, c);
                    let h = (i ^ counts[c] as usize).ilog2() as usize;
                    let b = i >> h << h;
                    for (w, &word) in witness.words().iter().enumerate() {
                        let index =
                            layout.offsets[c] + b * witness.words().len() + (w << h) + (i - b);
                        assert_eq!(stack[index], word);
                        value += scale * eq_index(x, w) * E::from(crate::K(word.0));
                    }
                }
            }
            let claim = EvaluationClaim { point, value };
            let mut writer = ProverState::from_label(label);
            let dense = prove(&mut writer, &program, &statement, &layout, &stack, &claim);
            let proof = writer.into_proof();
            let mut reader = ProofTranscript::new(
                &proof,
                Digest(keccak256::hash(label)),
                Digest([0; 32]),
                true,
            );
            let checked =
                crate::verifier::jagged::verify(&mut reader, &program, &statement, &layout, &claim)
                    .unwrap();
            reader.finish().unwrap();
            assert_eq!(dense.point, checked.point);
            assert_eq!(dense.value, checked.value);
            let expected = stack.iter().enumerate().fold(ZERO, |v, (i, w)| {
                v + eq_index(&dense.point, i) * E::from(crate::K(w.0))
            });
            assert_eq!(dense.value, expected);
            let mut forged = proof;
            *forged.stream.last_mut().unwrap() += ONE;
            let mut reader = ProofTranscript::new(
                &forged,
                Digest(keccak256::hash(label)),
                Digest([0; 32]),
                true,
            );
            assert!(
                crate::verifier::jagged::verify(&mut reader, &program, &statement, &layout, &claim)
                    .is_err()
            );
        }
    }
}
