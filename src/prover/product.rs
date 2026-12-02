#[cfg(feature = "flock")]
use super::word_view::WordAccess;
use super::{Execution, ProverState, scalar};
use crate::description::{Layout, WordSource};
use crate::transcript::grinding_bits;
use crate::verifier::product::{Boundary, SelectionClaims};
use crate::{Error, Program, Result, Statement};
#[cfg(not(feature = "flock"))]
use primitives::field::F128Unreduced;
use primitives::field::{F64, F128};

pub(crate) fn write_boundary(
    ps: &mut ProverState,
    statement: &Statement,
    execution: &Execution,
) -> Result<Boundary> {
    if execution.final_times.len() != statement.initial_ram.len() {
        return Err(Error::Statement("final RAM timestamps"));
    }
    for &time in &execution.final_times {
        ps.add_scalar(F128::new(time as u64, 0));
    }
    Ok(Boundary {
        final_times: execution.final_times.clone(),
    })
}

#[cfg(feature = "flock")]
type ProductResult = (SelectionClaims, SelectionLeaves);
#[cfg(not(feature = "flock"))]
type ProductResult = SelectionClaims;

struct BuiltSide {
    values: Vec<F128>,
    ones: Vec<std::ops::Range<usize>>,
    #[cfg(feature = "flock")]
    centered: Vec<Vec<Vec<F128>>>,
}

/// Reuse the actual tuple linear evaluations after removing beta and constants.
#[cfg(feature = "flock")]
pub(crate) struct SelectionLeaves {
    sides: [Vec<Vec<Vec<F128>>>; 2],
}
#[cfg(feature = "flock")]
impl SelectionLeaves {
    pub fn project(
        &self,
        layout: &Layout,
        counts: &[u32],
        point: &[F128],
        lambda: F128,
    ) -> Vec<Vec<F128>> {
        let mut out = counts
            .iter()
            .map(|&n| vec![F128::ZERO; n as usize])
            .collect::<Vec<_>>();
        for (c, row) in out.iter_mut().enumerate() {
            let Some(block) = layout.product.blocks[c] else {
                continue;
            };
            let (op, rest) = point.split_at(block.port_vars);
            let scale = super::eq_index(
                &rest[block.instance_vars..],
                block.offset >> block.variables(),
            );
            for (side, side_scale) in [(0, F128::ONE), (1, lambda)] {
                for (p, values) in self.sides[side][c].iter().enumerate() {
                    let scale = scale * side_scale * super::eq_index(op, p);
                    let (out, tail) = row.as_chunks_mut::<4>();
                    let (input, remainder) = values.as_chunks::<4>();
                    for (out, input) in out.iter_mut().zip(input) {
                        for (out, v) in out
                            .iter_mut()
                            .zip(primitives::field::mul4(*input, [scale; 4]))
                        {
                            *out += v;
                        }
                    }
                    for (out, &v) in tail.iter_mut().zip(remainder) {
                        *out += scale * v;
                    }
                }
            }
        }
        out
    }
}

/// A bit-affine source is K-linear when each output bit XORs the same input
/// words at that same bit position. Rotations and partial-word maps fall back
/// to the existing Boolean projection.
#[cfg(feature = "flock")]
pub(super) fn word_affine(rows: &[crate::description::AffineBit]) -> Option<(u64, Vec<usize>)> {
    if rows.len() != 64 {
        return None;
    }
    let words = rows[0]
        .terms
        .iter()
        .map(|&b| b as usize / 64)
        .collect::<Vec<_>>();
    let mut constant = 0u64;
    for (b, row) in rows.iter().enumerate() {
        if row.constant {
            constant |= 1u64 << b;
        }
        if row.terms.len() != words.len()
            || row
                .terms
                .iter()
                .zip(&words)
                .any(|(&input, &word)| input as usize != 64 * word + b)
        {
            return None;
        }
    }
    Some((constant, words))
}

pub(crate) fn prove(
    ps: &mut ProverState,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    execution: &Execution,
    _boundary: &Boundary,
) -> ProductResult {
    let degree = crate::verifier::product::fingerprint_degree(program, statement);
    tracing::info_span!("Fingerprint grind", degree = %degree)
        .in_scope(|| ps.grind(grinding_bits(degree)));
    let gamma = ps.sample_vec(layout.tuple_words);
    let beta = ps.sample();
    let leaf_span = tracing::info_span!("Tuple fingerprints").entered();
    let mut built = (0..2).map(|side| {
        let ports = |c: usize| {
            if side == 0 {
                &program.components[c].left
            } else {
                &program.components[c].right
            }
        };
        let mut order = (0..program.components.len())
            .filter(|&c| layout.product.blocks[c].is_some() && !ports(c).is_empty())
            .collect::<Vec<_>>();
        order.sort_by_key(|&c| layout.product.blocks[c].unwrap().offset);
        let extent = order.last().map_or(1, |&c| {
            let block = layout.product.blocks[c].unwrap();
            block.offset
                + (execution.components[c].instances.len() - 1) * (1 << block.port_vars)
                + ports(c).len()
        });
        let mut values = vec![F128::ONE; extent];
        let mut ones = Vec::new();
        #[cfg(feature = "flock")]
        let mut centered = vec![Vec::new(); program.components.len()];
        let mut end = 0;
        for c in order {
            let maps_span = tracing::info_span!("Tuple maps", component_id = c).entered();
            let state = &execution.components[c];
            let ports = ports(c);
            let block = layout.product.blocks[c].unwrap();
            let stride = 1usize << block.port_vars;
            let start = block.offset;
            if start > end {
                ones.push(end..start);
            }
            for i in 0..state.instances.len() - 1 {
                if ports.len() < stride {
                    ones.push(start + i * stride + ports.len()..start + (i + 1) * stride);
                }
            }
            end = start + (state.instances.len() - 1) * stride + ports.len();
            // LeanVM leaf.rs::LeafBlock: absorb constants once, then defer all
            // mixed-product reductions until the complete tuple has been summed.
            let forms = ports
                .iter()
                .enumerate()
                .map(|(_port, tuple)| {
                    let mut constant = beta;
                    let mut terms: Vec<(usize, F128)> = Vec::new();
                    let mut bits = None;
                    for (_word, (source, &g)) in tuple.iter().zip(&gamma).enumerate() {
                        #[cfg(feature = "flock")]
                        if let Some(plan) = execution
                            .compiled()
                            .port_words()
                            .source(c, side, _port, _word)
                        {
                            use super::port_words::Source;
                            let (offset, inputs) = match plan {
                                Source::Linear { constant, words } => (*constant, words.as_slice()),
                                Source::Bits { constant, index } => {
                                    (*constant, std::slice::from_ref(index))
                                }
                            };
                            constant += g.mul_base(F64(offset));
                            for &word in inputs {
                                if let Some((_, coefficient)) =
                                    terms.iter_mut().find(|(j, _)| *j == word)
                                {
                                    *coefficient += g;
                                } else {
                                    terms.push((word, g));
                                }
                            }
                            continue;
                        }
                        match source {
                            WordSource::Constant(v) => constant += g.mul_base(F64(*v)),
                            WordSource::Witness(j) => {
                                if let Some((_, coefficient)) =
                                    terms.iter_mut().find(|(k, _)| *k == *j as usize)
                                {
                                    *coefficient += g;
                                } else {
                                    terms.push((*j as usize, g));
                                }
                            }
                            WordSource::Affine(_) => {
                                let row = bits.get_or_insert_with(|| {
                                    vec![
                                        F128::ZERO;
                                        64 * program.components[c].witness_words as usize
                                    ]
                                });
                                constant +=
                                    crate::verifier::linear::pullback(source, g, row, |v| {
                                        F128::from(F64(v))
                                    });
                            }
                        }
                    }
                    (constant, terms, bits)
                })
                .collect::<Vec<_>>();
            let inputs = state
                .instances
                .iter()
                .map(|w| {
                    #[cfg(feature = "flock")]
                    {
                        w.word_view()
                    }
                    #[cfg(not(feature = "flock"))]
                    {
                        w.words()
                    }
                })
                .collect::<Vec<_>>();
            let affine = forms
                .iter()
                .map(|(_, _, bits)| {
                    bits.as_ref()
                        .map(|w| super::bit_linear::BitProjection::new(w).apply(&inputs))
                })
                .collect::<Vec<_>>();
            #[cfg(feature = "flock")]
            let products = TupleProducts::new(forms.iter().map(|(_, terms, _)| terms.as_slice()));
            #[cfg(feature = "flock")]
            let extra_maps = execution.compiled().port_words().extra(c);
            drop(maps_span);
            let leaves_span = tracing::info_span!("Tuple leaves", component_id = c).entered();
            parallel::chunks_mut(&mut values[start..end], 128 * stride, |task, out| {
                #[cfg(feature = "flock")]
                let mut scratch = products.scratch();
                #[cfg(feature = "flock")]
                if out.len() >= 32 {
                    let mut coefficients = vec![F64::ZERO; 2 * out.len()];
                    let n = out.len().div_ceil(stride);
                    let mut scratch4 = vec![[F64::ZERO; 4]; products.words.len()];
                    let full = n / 4 * 4;
                    for i in (0..full).step_by(4) {
                        let rows = std::array::from_fn(|j| inputs[128 * task + i + j]);
                        products.gather4_mapped(&rows, &mut scratch4, extra_maps);
                        for port in 0..products.ports.len() {
                            let values = products.dot4_coefficients(port, &scratch4);
                            for j in 0..4 {
                                let offset = 2 * ((i + j) * stride + port);
                                coefficients[offset..offset + 2].copy_from_slice(&values[j]);
                            }
                        }
                    }
                    for (i, row) in coefficients.chunks_mut(2 * stride).enumerate().skip(full) {
                        if products.ports.len() == 1 {
                            row[..2].copy_from_slice(
                                &products.single_coefficients(inputs[128 * task + i], extra_maps),
                            );
                            continue;
                        }
                        products.gather_mapped(inputs[128 * task + i], &mut scratch, extra_maps);
                        for (port, out) in row.chunks_exact_mut(2).enumerate().take(forms.len()) {
                            out.copy_from_slice(&products.dot_coefficients(port, &mut scratch));
                        }
                    }
                    primitives::field::gf2_64x2::from_coefficient_slice(&coefficients, out);
                    for (i, row) in out.chunks_mut(stride).enumerate() {
                        for (port, leaf) in row.iter_mut().enumerate() {
                            if let Some((constant, _, _)) = forms.get(port) {
                                *leaf += *constant
                                    + affine[port]
                                        .as_ref()
                                        .map_or(F128::ZERO, |v| v[128 * task + i]);
                            } else {
                                *leaf = F128::ONE;
                            }
                        }
                    }
                    return;
                }
                for (i, row) in out.chunks_mut(stride).enumerate() {
                    let words = inputs[128 * task + i];
                    #[cfg(feature = "flock")]
                    if products.ports.len() == 1 {
                        let [a, b] = products.single_coefficients(words, extra_maps);
                        row[0] = forms[0].0
                            + F128::from_coeffs(a, b)
                            + affine[0].as_ref().map_or(F128::ZERO, |v| v[128 * task + i]);
                        continue;
                    }
                    #[cfg(feature = "flock")]
                    products.gather_mapped(words, &mut scratch, extra_maps);
                    for (_port, ((leaf, (constant, _terms, _)), affine)) in
                        row.iter_mut().zip(&forms).zip(&affine).enumerate()
                    {
                        #[cfg(feature = "flock")]
                        let sum = products.dot(_port, &mut scratch);
                        #[cfg(not(feature = "flock"))]
                        let sum = _terms
                            .iter()
                            .fold(F128Unreduced::ZERO, |sum, &(j, g)| {
                                sum ^ g.mul_base_unreduced(words[j])
                            })
                            .reduce();
                        *leaf = *constant
                            + sum
                            + affine.as_ref().map_or(F128::ZERO, |v| v[128 * task + i]);
                    }
                }
            });
            drop(leaves_span);
            #[cfg(feature = "flock")]
            {
                let _span = tracing::info_span!("Tuple capture", component_id = c).entered();
                centered[c] = forms
                    .iter()
                    .enumerate()
                    .map(|(p, (constant, _, _))| {
                        (0..state.instances.len())
                            .map(|i| values[start + i * stride + p] + *constant)
                            .collect()
                    })
                    .collect();
            }
        }
        if end < extent {
            ones.push(end..extent);
        }
        BuiltSide {
            values,
            ones,
            #[cfg(feature = "flock")]
            centered,
        }
    });
    let left = built.next().unwrap();
    let right = built.next().unwrap();
    let leaves = [left.values, right.values];
    let identities = [left.ones, right.ones];
    #[cfg(feature = "flock")]
    let centered = SelectionLeaves {
        sides: [left.centered, right.centered],
    };
    drop(leaf_span);
    let (point, values) = tracing::info_span!("Product GKR").in_scope(|| {
        crate::kernels::product_gkr::prove_products(layout.operation_vars(), leaves, identities, ps)
    });
    let point = point.into_iter().map(scalar).collect::<Vec<_>>();
    let values = std::array::from_fn(|side| {
        scalar(values[side])
            + crate::transcript::ONE
            + (scalar(beta) + crate::transcript::ONE)
                * crate::verifier::product::active_weight(program, statement, layout, &point, side)
    });
    let claims = SelectionClaims {
        point,
        values,
        gamma: gamma.into_iter().map(scalar).collect(),
    };
    #[cfg(feature = "flock")]
    return (claims, centered);
    #[cfg(not(feature = "flock"))]
    claims
}

/// A component side's tuple products, with repeated K→A embeddings removed.
/// Only words referenced by whole-word tuple terms are cached; the large Boolean
/// check witness is never expanded into field elements. Scratch is reused for
/// every instance in one parallel job.
#[cfg(feature = "flock")]
struct TupleProducts {
    words: Vec<usize>,
    ports: Vec<(Vec<usize>, primitives::field::gf2_64x2::BaseDot)>,
    max_terms: usize,
}
#[cfg(feature = "flock")]
impl TupleProducts {
    fn new<'a>(forms: impl Iterator<Item = &'a [(usize, F128)]>) -> Self {
        let forms = forms.collect::<Vec<_>>();
        let mut words = forms
            .iter()
            .flat_map(|f| f.iter().map(|&(j, _)| j))
            .collect::<Vec<_>>();
        words.sort_unstable();
        words.dedup();
        let ports = forms
            .iter()
            .map(|form| {
                form.iter()
                    .map(|&(j, g)| (words.binary_search(&j).unwrap(), g))
                    .unzip()
            })
            .collect::<Vec<(Vec<usize>, Vec<F128>)>>();
        let max_terms = ports.iter().map(|p| p.0.len()).max().unwrap_or(0);
        Self {
            words,
            ports: ports
                .into_iter()
                .map(|(indices, weights)| {
                    (indices, primitives::field::gf2_64x2::BaseDot::new(&weights))
                })
                .collect(),
            max_terms,
        }
    }
    fn scratch(&self) -> (Vec<F64>, Vec<F64>) {
        (
            vec![F64::ZERO; self.words.len()],
            vec![F64::ZERO; self.max_terms],
        )
    }
    #[cfg(test)]
    fn gather<T: WordAccess + Copy>(&self, words: T, scratch: &mut (Vec<F64>, Vec<F64>)) {
        self.gather_mapped(words, scratch, &[]);
    }
    fn gather_mapped<T: WordAccess + Copy>(
        &self,
        words: T,
        scratch: &mut (Vec<F64>, Vec<F64>),
        maps: &[super::port_words::BitWord],
    ) {
        for (out, &j) in scratch.0.iter_mut().zip(&self.words) {
            *out = if j < words.len() {
                words.word(j)
            } else {
                maps[j - words.len()].evaluate(words)
            };
        }
    }
    fn single_coefficients<T: WordAccess + Copy>(
        &self,
        words: T,
        maps: &[super::port_words::BitWord],
    ) -> [F64; 2] {
        let (indices, coefficients) = &self.ports[0];
        coefficients.eval_coefficients_by(|i| {
            let j = self.words[indices[i]];
            if j < words.len() {
                words.word(j)
            } else {
                maps[j - words.len()].evaluate(words)
            }
        })
    }
    fn gather4_mapped<T: WordAccess + Copy>(
        &self,
        words: &[T; 4],
        out: &mut [[F64; 4]],
        maps: &[super::port_words::BitWord],
    ) {
        for (out, &j) in out.iter_mut().zip(&self.words) {
            *out = if j < words[0].len() {
                words.map(|row| row.word(j))
            } else {
                maps[j - words[0].len()].evaluate4(words)
            };
        }
    }
    fn dot4_coefficients(&self, port: usize, values: &[[F64; 4]]) -> [[F64; 2]; 4] {
        let (indices, coefficients) = &self.ports[port];
        coefficients.eval_coefficients4_by(|i| values[indices[i]])
    }
    fn dot(&self, port: usize, scratch: &mut (Vec<F64>, Vec<F64>)) -> F128 {
        let [a, b] = self.dot_coefficients(port, scratch);
        F128::from_coeffs(a, b)
    }
    fn dot_coefficients(&self, port: usize, scratch: &mut (Vec<F64>, Vec<F64>)) -> [F64; 2] {
        let (indices, coefficients) = &self.ports[port];
        let values = &mut scratch.1[..indices.len()];
        for (out, &j) in values.iter_mut().zip(indices) {
            *out = scratch.0[j];
        }
        coefficients.eval_coefficients(values)
    }
}

#[cfg(all(test, feature = "flock"))]
mod tests {
    use super::*;
    #[test]
    fn cached_tuple_products_match_scalar_mixed_products() {
        use primitives::field::F128Unreduced;
        let mut seed = 0x9e3779b97f4a7c15u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let forms = [0, 1, 3, 4, 7, 8, 15, 16, 65].map(|n| {
            (0..n)
                .map(|_| (next() as usize % 11, F128::new(next(), next())))
                .collect::<Vec<_>>()
        });
        let products = TupleProducts::new(forms.iter().map(Vec::as_slice));
        assert!(products.words.len() <= 11);
        let mut scratch = products.scratch();
        for _ in 0..20 {
            let words = (0..128).map(|_| F64(next())).collect::<Vec<_>>();
            products.gather(&words, &mut scratch);
            for (port, form) in forms.iter().enumerate() {
                let expected = form.iter().fold(F128Unreduced::ZERO, |s, &(j, g)| {
                    s ^ g.mul_base_unreduced(words[j])
                });
                assert_eq!(products.dot(port, &mut scratch), expected.reduce());
            }
        }
        let words =
            std::array::from_fn::<_, 4, _>(|_| (0..128).map(|_| F64(next())).collect::<Vec<_>>());
        let rows = words.each_ref().map(Vec::as_slice);
        let mut gathered = vec![[F64::ZERO; 4]; products.words.len()];
        products.gather4_mapped(&rows, &mut gathered, &[]);
        for (port, form) in forms.iter().enumerate() {
            let actual = products.dot4_coefficients(port, &gathered);
            for lane in 0..4 {
                let expected = form
                    .iter()
                    .fold(F128Unreduced::ZERO, |s, &(j, g)| {
                        s ^ g.mul_base_unreduced(words[lane][j])
                    })
                    .reduce();
                assert_eq!(
                    F128::from_coeffs(actual[lane][0], actual[lane][1]),
                    expected
                );
            }
        }
    }
}

#[cfg(all(test, feature = "flock"))]
#[test]
fn whole_word_affine_detection_preserves_constants_duplicates_and_high_bits() {
    use crate::description::AffineBit;
    for source in [vec![], vec![0], vec![3, 0, 3, 7]] {
        let rows = (0..64)
            .map(|b| AffineBit {
                constant: b % 3 == 0,
                terms: source.iter().map(|&w| (64 * w + b) as u32).collect(),
            })
            .collect::<Vec<_>>();
        let (constant, indices) = word_affine(&rows).unwrap();
        let words = (0..8)
            .map(|i| (i as u64 + 3).wrapping_mul(0x9e3779b97f4a7c15))
            .collect::<Vec<_>>();
        let expected = rows.iter().enumerate().fold(0u64, |value, (b, row)| {
            let bit = row.terms.iter().fold(row.constant, |v, &j| {
                v ^ (words[j as usize / 64] >> (j % 64) & 1 != 0)
            });
            value | u64::from(bit) << b
        });
        assert_eq!(
            indices.iter().fold(constant, |v, &w| v ^ words[w]),
            expected
        );
        let mut rotated = rows;
        rotated[63].terms.push(0);
        assert!(word_affine(&rotated).is_none());
    }
}
