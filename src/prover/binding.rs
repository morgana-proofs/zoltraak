//! One shared witness binding for product and Boolean terminal claims.

use super::bit_linear::{project, project_many};
use super::padded::Prefix;
use super::{Execution, ProverState, scalar};
use crate::claims::SliceClaim;
use crate::description::Layout;
use crate::witness_claim::WitnessClaim;
use primitives::field::F128;
use primitives::multilinear::{eq_table, poly_eval};

pub(crate) struct Pending {
    pub claim: WitnessClaim<F128>,
    pub projected: Option<Vec<Vec<F128>>>,
}

impl Pending {
    pub(crate) fn new(claim: WitnessClaim<F128>) -> Self {
        Self {
            claim,
            projected: None,
        }
    }

    pub(crate) fn boundary(mut claim: WitnessClaim<F128>, execution: &Execution) -> Self {
        let projected = project(execution, &claim.weights);
        claim.value = projected
            .iter()
            .zip(&claim.instances)
            .map(|(p, weight)| {
                p.iter()
                    .enumerate()
                    .map(|(i, &v)| v * weight.at(i, F128::ONE))
                    .sum::<F128>()
            })
            .sum();
        Self {
            claim,
            projected: Some(projected),
        }
    }
}

pub(crate) fn prove(
    ps: &mut ProverState,
    execution: &Execution,
    pending: Vec<Pending>,
    layout: &Layout,
) -> SliceClaim {
    prove_inner(
        ps,
        execution,
        pending,
        layout,
        #[cfg(feature = "flock")]
        None,
        #[cfg(feature = "flock")]
        None,
    )
}

#[cfg(feature = "flock")]
pub(crate) fn prove_ports(
    ps: &mut ProverState,
    execution: &Execution,
    pending: Vec<Pending>,
    packed: crate::flock::PackedWitness,
    ports: &crate::flock::reduction::PortLayout,
) -> SliceClaim {
    // The caller supplies compact coefficients and the matching centered-tuple
    // projection. No original-width coefficient or witness scan is needed.
    debug_assert!(pending.iter().all(|p| p.projected.is_some()));
    prove_inner(
        ps,
        execution,
        pending,
        &ports.layout,
        Some(&packed),
        Some(&ports.words),
    )
}

fn prove_inner(
    ps: &mut ProverState,
    execution: &Execution,
    mut pending: Vec<Pending>,
    layout: &Layout,
    #[cfg(feature = "flock")] packed: Option<&crate::flock::PackedWitness>,
    #[cfg(feature = "flock")] word_map: Option<&[Vec<usize>]>,
) -> SliceClaim {
    ps.grind(crate::transcript::grinding_bits(
        pending.len().saturating_sub(1) as u128,
    ));
    let lambda = ps.sample();
    let mut scale = F128::ONE;
    let scales = pending
        .iter()
        .map(|_| {
            let s = scale;
            scale *= lambda;
            s
        })
        .collect::<Vec<_>>();
    let mut value: F128 = pending
        .iter()
        .zip(&scales)
        .map(|(p, &s)| s * p.claim.value)
        .sum();
    let preparation = tracing::info_span!("Witness projections").entered();
    let missing = pending
        .iter()
        .filter(|p| p.projected.is_none())
        .map(|p| p.claim.weights.as_slice())
        .collect::<Vec<_>>();
    let mut projected = project_many(execution, &missing).into_iter();
    for claim in &mut pending {
        if claim.projected.is_none() {
            claim.projected = Some(projected.next().unwrap());
        }
    }
    let mut tables = pending
        .iter_mut()
        .map(|p| {
            let projected = p.projected.take().unwrap();
            projected
                .into_iter()
                .zip(&p.claim.instances)
                .enumerate()
                .map(|(c, (values, h))| {
                    let mut weights = Vec::new();
                    if !p.claim.weights[c].is_empty() {
                        let tail = eq_table(&h.tail);
                        let tail = if let Some(shift) = &h.shift {
                            (0..1usize << shift.variables)
                                .map(|q| tail.get(shift.offset + q).copied().unwrap_or(F128::ZERO))
                                .collect()
                        } else {
                            tail
                        };
                        weights.reserve_exact(tail.len() * h.head.len() + 1);
                        weights.extend(
                            tail.iter()
                                .flat_map(|&t| h.head.iter().map(move |&v| h.scale * t * v)),
                        );
                    }
                    // Keep transparent coefficients even for an empty witness
                    // component: subsequent component folds have cross terms.
                    // Only an empty coefficient row is an absent functional.
                    (Prefix::from_vec(values), Prefix::from_vec(weights))
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    drop(preparation);
    let mut instance = Vec::new();
    for _ in 0..layout.y {
        let messages = tracing::info_span!("Witness instance messages").entered();
        let mut coefficients = [F128::ZERO; 3];
        for (table, &scale) in tables.iter().zip(&scales) {
            for (a, b) in table {
                for start in (0..a.len().div_ceil(2)).step_by(128) {
                    let n = (a.len().div_ceil(2) - start).min(128);
                    let (mut av, mut bv) = ([F128::ZERO; 256], [F128::ZERO; 256]);
                    a.fill(2 * start, &mut av[..2 * n]);
                    b.fill(2 * start, &mut bv[..2 * n]);
                    let h = crate::kernels::sumcheck::product_round(&av[..2 * n], &bv[..2 * n]);
                    for i in [0, 2] {
                        coefficients[i] += scale * h[i];
                    }
                }
            }
        }
        drop(messages);
        coefficients[1] = value + coefficients[2];
        ps.add_round_poly(&coefficients, false);
        let r = ps.sample();
        value = poly_eval(&coefficients, r);
        instance.push(r);
        let _folds = tracing::info_span!("Witness instance folds").entered();
        for table in &mut tables {
            for (a, b) in table {
                a.bind(r);
                b.bind(r);
            }
        }
    }
    let join = tracing::info_span!("Witness coefficient join").entered();
    let mut weights = pending[0]
        .claim
        .weights
        .iter()
        .map(|w| vec![F128::ZERO; w.len()])
        .collect::<Vec<_>>();
    for ((p, table), &scale) in pending.iter().zip(&tables).zip(&scales) {
        for (c, row) in weights.iter_mut().enumerate() {
            let scale = scale * table[c].1.at(0);
            #[cfg(feature = "flock")]
            add_scaled(row, scale, &p.claim.weights[c]);
            #[cfg(not(feature = "flock"))]
            for (out, &w) in row.iter_mut().zip(&p.claim.weights[c]) {
                *out += scale * w;
            }
        }
    }
    drop(join);
    #[cfg(not(feature = "flock"))]
    let inputs = execution
        .components
        .iter()
        .map(|s| s.prover.inputs())
        .collect::<Vec<_>>();
    #[cfg(not(feature = "flock"))]
    let at_instance = super::gkr::open::at_instance(&inputs, &instance);
    #[cfg(feature = "flock")]
    let at_instance = {
        let inputs = execution
            .components
            .iter()
            .map(|state| {
                state
                    .instances
                    .iter()
                    .map(|w| w.word_view())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let widths = weights.iter().map(Vec::len).collect::<Vec<_>>();
        super::gkr::open::at_instance_words_masked(&inputs, &instance, &widths, packed, word_map)
    };

    let (local, values) = super::gkr::open::prove_local(ps, at_instance, weights, layout, value);
    let word_vars = layout.x - 6;
    SliceClaim {
        point: [&local[..word_vars], &instance, &local[word_vars..]]
            .concat()
            .into_iter()
            .map(scalar)
            .collect(),
        values: values.map(scalar),
    }
}

/// Stream a scaled coefficient row through Flock's four-lane multiplier.
#[cfg(feature = "flock")]
fn add_scaled(out: &mut [F128], scale: F128, values: &[F128]) {
    if scale == F128::ZERO {
        return;
    }
    let n = out.len().min(values.len());
    let (blocks, tail) = out[..n].as_chunks_mut::<4>();
    let (values, remainder) = values[..n].as_chunks::<4>();
    for (out, values) in blocks.iter_mut().zip(values) {
        let products = primitives::field::mul4([scale; 4], *values);
        for (out, product) in out.iter_mut().zip(products) {
            *out += product;
        }
    }
    for (out, &v) in tail.iter_mut().zip(remainder) {
        *out += scale * v;
    }
}

#[cfg(test)]
mod tests {
    use super::super::{eq_index, native_point};
    use super::*;
    use crate::boolean::BooleanClaim;
    use crate::description::{AffineBit, Component, Layer, WordSource};
    use crate::prover::{CompiledProgram, witness::DenseWitness};
    use crate::transcript::ProofTranscript;
    use crate::witness_claim::InstanceWeight;
    use crate::{Digest, Program, Statement};

    #[test]
    fn joint_binding_matches_original_words_for_distinct_instance_functionals() {
        let counts = vec![0, 1, 3, 16, 17, 513];
        let mut program = Program {
            version: crate::PROTOCOL_VERSION,
            entry: 1,
            components: (0..6)
                .map(|c| Component {
                    relation: Default::default(),
                    witness_words: 1 + c % 3,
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
        program.components[1].right = vec![vec![WordSource::Constant(0), WordSource::Constant(1)]];
        let statement = Statement {
            counts: counts.clone(),
            public_input: vec![],
            initial_ram: vec![],
            final_ram: vec![],
            read_once: vec![],
            log_inv_rate: 1,
        };
        let mut execution = Execution::new(&CompiledProgram::new(&program, Digest([0; 32])));
        let mut layout = execution.compiled().layout(&statement).unwrap();
        layout.y += 3;
        for (c, &count) in counts.iter().enumerate() {
            execution.spawn_batch(c, count as usize, |i| {
                DenseWitness::new(
                    (0..program.components[c].witness_words)
                        .map(|w| {
                            (i as u64 + 3)
                                .wrapping_mul(0x9e3779b97f4a7c15)
                                .rotate_left(11 * w + c as u32)
                        })
                        .collect(),
                )
            });
        }
        execution.prepare(&program, &layout);
        let field = |i: usize| F128::new((11 * i + 3) as u64, (17 * i + 7) as u64);
        let mut claims = (0..3)
            .map(|t| {
                let weights = program
                    .components
                    .iter()
                    .enumerate()
                    .map(|(c, component)| {
                        (0..64 * component.witness_words as usize)
                            .map(|b| field(7 * t + 13 * c + b))
                            .collect()
                    })
                    .collect();
                if t == 0 {
                    WitnessClaim {
                        value: F128::ZERO,
                        weights,
                        instances: counts
                            .iter()
                            .enumerate()
                            .map(|(c, &n)| {
                                let point = (0..crate::description::ceil_log(n as usize))
                                    .map(|i| field(19 + c + i))
                                    .collect::<Vec<_>>();
                                InstanceWeight::equality(&point, F128::ONE)
                            })
                            .collect(),
                    }
                } else {
                    WitnessClaim::boolean(
                        BooleanClaim {
                            value: F128::ZERO,
                            mu: std::array::from_fn(|i| field(t * 23 + i)),
                            point: (0..layout.y - 4).map(|i| field(t * 31 + i)).collect(),
                            weights,
                        },
                        &counts,
                        F128::ONE,
                    )
                }
            })
            .collect::<Vec<_>>();
        for claim in &mut claims {
            // Independent scalar oracle, deliberately bypassing BitFold and packed input views.
            claim.value = execution
                .components
                .iter()
                .enumerate()
                .map(|(c, state)| {
                    state
                        .instances
                        .iter()
                        .enumerate()
                        .map(|(i, witness)| {
                            let words = witness.words();
                            let sum: F128 = claim.weights[c]
                                .iter()
                                .enumerate()
                                .filter(|(b, _)| words[b / 64].0 >> (b % 64) & 1 == 1)
                                .map(|(_, &v)| v)
                                .sum();
                            sum * claim.instances[c].at(i, F128::ONE)
                        })
                        .sum::<F128>()
                })
                .sum();
        }
        let mut pending = claims.iter().cloned().map(Pending::new).collect::<Vec<_>>();
        pending[2] = Pending::boundary(claims[2].clone(), &execution);
        assert_eq!(pending[2].claim.value, claims[2].value);
        let label = b"joint-witness-oracle";
        let mut writer = ProverState::from_label(label);
        let actual = prove(&mut writer, &execution, pending, &layout);
        let proof = writer.into_proof();
        let claims = claims
            .into_iter()
            .map(|c| WitnessClaim {
                value: scalar(c.value),
                weights: c
                    .weights
                    .into_iter()
                    .map(|w| w.into_iter().map(scalar).collect())
                    .collect(),
                instances: c
                    .instances
                    .into_iter()
                    .map(|h| InstanceWeight {
                        head: h.head.into_iter().map(scalar).collect(),
                        tail: h.tail.into_iter().map(scalar).collect(),
                        scale: scalar(h.scale),
                        shift: h.shift,
                    })
                    .collect(),
            })
            .collect::<Vec<_>>();
        let mut reader = ProofTranscript::new(
            &proof,
            Digest(keccak256::hash(label)),
            Digest([0; 32]),
            true,
        );
        let verified =
            crate::verifier::coefficients::reduce_dense(&mut reader, &claims, &layout).unwrap();
        reader.finish().unwrap();
        assert_eq!(actual.point, verified.point);
        assert_eq!(actual.values, verified.values);
        let point = native_point(&actual.point);
        let word_vars = layout.x - 6;
        let mut expected = [F128::ZERO; 64];
        for (c, state) in execution.components.iter().enumerate() {
            for (i, witness) in state.instances.iter().enumerate() {
                for (w, word) in witness.words().iter().enumerate() {
                    let scale = eq_index(&point[..word_vars], w)
                        * eq_index(&point[word_vars..word_vars + layout.y], i)
                        * eq_index(&point[word_vars + layout.y..], c);
                    for (b, out) in expected.iter_mut().enumerate() {
                        if word.0 >> b & 1 == 1 {
                            *out += scale;
                        }
                    }
                }
            }
        }
        assert_eq!(actual.values, expected.map(scalar));
        let mut wrong = claims;
        wrong[0].value += crate::transcript::ONE;
        let mut reader = ProofTranscript::new(
            &proof,
            Digest(keccak256::hash(label)),
            Digest([0; 32]),
            true,
        );
        assert!(crate::verifier::coefficients::reduce_dense(&mut reader, &wrong, &layout).is_err());
    }
}
