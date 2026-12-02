//! Prepared sparse column maps and deferred committed-witness functionals.
//!
//! Matrices are prepared once. Proof verification keeps their source weights
//! and contracts only referenced columns at the final word query.

use super::matrices::WireWeights;
use super::multiclaim::OpeningClaim;
use super::product::SelectionClaims;
use crate::boolean::{BooleanClaim, active_weight};
use crate::description::{AffineBit, Component, Layout, WordSource};
use crate::transcript::{ONE, ZERO, eq_kernel};
use crate::witness_claim::{InstanceWeight, boolean_instances, eq_index};
use crate::{E, Program};
use std::ops::Range;
use std::sync::Arc;

/// Sparse transpose, indexed only by columns that occur in the public map.
#[derive(Default)]
pub(crate) struct Columns {
    columns: Vec<usize>,
    starts: Vec<usize>,
    rows: Vec<usize>,
    constants: Vec<usize>,
}

impl Columns {
    fn from_edges(mut edges: Vec<(usize, usize)>, constants: Vec<usize>) -> Self {
        edges.sort_unstable();
        let mut out = Self {
            constants,
            ..Self::default()
        };
        for (column, row) in edges {
            if out.columns.last() != Some(&column) {
                out.columns.push(column);
                out.starts.push(out.rows.len());
            }
            out.rows.push(row);
        }
        out.starts.push(out.rows.len());
        out
    }

    fn new(rows: &[AffineBit], columns: Range<usize>, constants: bool) -> Self {
        let mut edges = Vec::new();
        let mut affine = Vec::new();
        for (i, row) in rows.iter().enumerate() {
            if constants && row.constant {
                affine.push(i);
            }
            for &column in &row.terms {
                if columns.contains(&(column as usize)) {
                    edges.push((column as usize - columns.start, i));
                }
            }
        }
        Self::from_edges(edges, affine)
    }

    fn entries<'a>(&'a self, source: &'a [E]) -> impl Iterator<Item = (usize, E)> + 'a {
        self.columns
            .iter()
            .zip(self.starts.windows(2))
            .map(|(&column, range)| {
                let value = E::sum(self.rows[range[0]..range[1]].iter().map(|&r| source[r]));
                (column, value)
            })
    }

    fn affine(&self, source: &[E]) -> E {
        E::sum(self.constants.iter().map(|&r| source[r]))
    }

    fn transpose(&self, source: &[E], scale: E, width: usize) -> Vec<E> {
        let mut out = vec![ZERO; width];
        for (column, value) in self.entries(source) {
            out[column] = scale * value;
        }
        out
    }

    fn accumulate(&self, source: &[E], query: &WordQuery<'_>, scale: E, out: &mut [E; 64]) {
        let (mut previous, mut word_scale) = (usize::MAX, ZERO);
        for (column, value) in self.entries(source) {
            let word = column / 64;
            if previous != word {
                previous = word;
                word_scale = scale * query.at(word);
            }
            out[column % 64] += word_scale * value;
        }
    }
}

/// The existing bounded-low-prefix equality pattern, independent of word width.
pub(crate) struct WordQuery<'a> {
    low: Vec<E>,
    high: &'a [E],
    #[cfg(feature = "flock")]
    mapping: Option<&'a [usize]>,
}

impl<'a> WordQuery<'a> {
    pub(crate) fn new(point: &'a [E]) -> Self {
        let (low, high) = point.split_at(point.len().min(8));
        Self {
            low: eq_kernel(low),
            high,
            #[cfg(feature = "flock")]
            mapping: None,
        }
    }

    #[cfg(feature = "flock")]
    pub(crate) fn mapped(&self, mapping: &'a [usize]) -> Self {
        Self {
            low: self.low.clone(),
            high: self.high,
            mapping: Some(mapping),
        }
    }

    fn at(&self, word: usize) -> E {
        #[cfg(feature = "flock")]
        let word = if let Some(mapping) = self.mapping {
            let word = mapping.get(word).copied().unwrap_or(usize::MAX);
            if word == usize::MAX {
                return ZERO;
            }
            word
        } else {
            word
        };
        let low = self.low[word & (self.low.len() - 1)];
        if self.high.is_empty() {
            low
        } else {
            low * eq_index(self.high, word / self.low.len(), ONE)
        }
    }
}

struct AlignedWord {
    input: usize,
    port: usize,
    word: usize,
}

struct ConstantWord {
    port: usize,
    word: usize,
    value: u64,
}

struct AffineWord {
    port: usize,
    word: usize,
    bits: u64,
}

#[derive(Default)]
pub(crate) struct TupleMap {
    left: usize,
    right: usize,
    aligned: Vec<AlignedWord>,
    constants: Vec<ConstantWord>,
    affine_words: Vec<AffineWord>,
    affine: Columns,
}

impl TupleMap {
    fn new(component: &Component) -> Self {
        let mut out = Self {
            left: component.left.len(),
            right: component.right.len(),
            ..Self::default()
        };
        let (mut edges, mut row_index) = (Vec::new(), 0);
        for (port, tuple) in component.left.iter().chain(&component.right).enumerate() {
            for (word, source) in tuple.iter().enumerate() {
                let constant = match source {
                    WordSource::Constant(value) => *value,
                    WordSource::Witness(input) => {
                        out.aligned.push(AlignedWord {
                            input: *input as usize,
                            port,
                            word,
                        });
                        0
                    }
                    WordSource::Affine(rows) => {
                        let (mut bits, mut constant) = (0, 0);
                        for (b, row) in rows.iter().enumerate() {
                            if row.constant {
                                constant |= 1u64 << b;
                            }
                            if !row.terms.is_empty() {
                                bits |= 1u64 << b;
                                edges.extend(
                                    row.terms.iter().map(|&column| (column as usize, row_index)),
                                );
                                row_index += 1;
                            }
                        }
                        if bits != 0 {
                            out.affine_words.push(AffineWord { port, word, bits });
                        }
                        constant
                    }
                };
                if constant != 0 {
                    out.constants.push(ConstantWord {
                        port,
                        word,
                        value: constant,
                    });
                }
            }
        }
        out.aligned.sort_unstable_by_key(|w| w.input);
        out.affine = Columns::from_edges(edges, Vec::new());
        out
    }

    fn bind<'a>(&'a self, ports: Vec<E>, gamma: Arc<Vec<E>>) -> (Coefficients<'a>, E) {
        let constant = E::sum(
            self.constants
                .iter()
                .map(|w| ports[w.port] * gamma[w.word] * E::from(crate::K(w.value))),
        );
        let mut source = Vec::new();
        for word in &self.affine_words {
            let scale = ports[word.port] * gamma[word.word];
            let mut bits = word.bits;
            while bits != 0 {
                let b = bits.trailing_zeros();
                source.push(scale * E::from(crate::K(1u64 << b)));
                bits &= bits - 1;
            }
        }
        (
            Coefficients::Tuples {
                map: self,
                ports,
                gamma,
                affine: source,
            },
            constant,
        )
    }
}

/// No committed-input-width array is stored in a verifier claim.
pub(crate) enum Coefficients<'a> {
    Rows {
        map: &'a Columns,
        source: Arc<Vec<E>>,
        scale: E,
    },
    Tuples {
        map: &'a TupleMap,
        ports: Vec<E>,
        gamma: Arc<Vec<E>>,
        affine: Vec<E>,
    },
}

impl Coefficients<'_> {
    pub(crate) fn accumulate(
        &self,
        query: &WordQuery<'_>,
        scale: E,
        out: &mut [E; 64],
        packed: &mut E,
    ) {
        match self {
            Self::Rows {
                map,
                source,
                scale: row_scale,
            } => map.accumulate(source, query, scale * *row_scale, out),
            Self::Tuples {
                map,
                ports,
                gamma,
                affine,
            } => {
                map.affine.accumulate(affine, query, scale, out);
                let mut total = ZERO;
                let mut remaining = &map.aligned[..];
                while let Some(first) = remaining.first() {
                    let end = remaining.partition_point(|w| w.input == first.input);
                    let coefficient = E::sum(
                        remaining[..end]
                            .iter()
                            .map(|w| ports[w.port] * gamma[w.word]),
                    );
                    total += query.at(first.input) * coefficient;
                    remaining = &remaining[end..];
                }
                // Aligned tuple words share the polynomial basis. Keep one
                // packed scalar and expand its 64 basis multiples only once.
                *packed += scale * total;
            }
        }
    }
}

struct ComponentMaps {
    initial: Columns,
    output_state: Columns,
    output_witness: Columns,
    state_width: usize,
    residual_rows: usize,
    height: usize,
    tuples: TupleMap,
}

/// Public entry, residual and tuple maps prepared once from the program.
/// Contains sparse wiring indices and program constants, with no execution data.
pub struct PreparedBoundaryMaps {
    components: Vec<ComponentMaps>,
}

impl PreparedBoundaryMaps {
    /// The fixed Verifier calls this after checking the public program.
    pub fn new(program: &Program) -> Self {
        let components = program
            .components
            .iter()
            .map(|c| {
                let width = c.layers.last().map_or(0, |layer| layer.left.len());
                ComponentMaps {
                    initial: Columns::new(&c.initial, 0..64 * c.witness_words as usize, true),
                    output_state: Columns::new(&c.residual, 0..width, true),
                    output_witness: Columns::new(
                        &c.residual,
                        width..width + 64 * c.witness_words as usize,
                        false,
                    ),
                    state_width: width,
                    residual_rows: c.residual.len(),
                    height: c.layers.len(),
                    tuples: TupleMap::new(c),
                }
            })
            .collect();
        Self { components }
    }

    pub(crate) fn selection<'a>(
        &'a self,
        counts: &[u32],
        layout: &Layout,
        claims: &SelectionClaims,
        lambda: E,
    ) -> OpeningClaim<'a> {
        let _span = super::profile::span!("Verify tuple transpose");
        let mut value = claims.values[0] + lambda * claims.values[1];
        let gamma = Arc::new(claims.gamma.clone());
        let (mut coefficients, mut instances) = (Vec::new(), Vec::new());
        for (c, maps) in self.components.iter().enumerate() {
            let Some(block) = layout.product.blocks[c] else {
                coefficients.push(None);
                instances.push(InstanceWeight::equality(&[], ONE));
                continue;
            };
            let (op, yz) = claims.point.split_at(block.port_vars);
            let (y, high) = yz.split_at(block.instance_vars);
            let cw = eq_index(high, block.offset >> block.variables(), ONE);
            let matrix = super::profile::span!("Verify tuple matrix");
            let ports = [(maps.tuples.left, ONE), (maps.tuples.right, lambda)]
                .into_iter()
                .flat_map(|(n, side)| (0..n).map(move |i| side * eq_index(op, i, ONE) * cw))
                .collect();
            let (coefficient, constant) = maps.tuples.bind(ports, gamma.clone());
            drop(matrix);
            let factor = super::profile::span!("Verify tuple instance factors");
            let instance = InstanceWeight::equality(y, ONE);
            let prefix = active_weight(
                &std::array::from_fn(|i| instance.head.get(i).copied().unwrap_or_default()),
                &instance.tail,
                counts[c] as usize,
                ONE,
            );
            value += constant * prefix;
            drop(factor);
            coefficients.push(Some(coefficient));
            instances.push(instance);
        }
        OpeningClaim {
            value,
            coefficients,
            instances,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn output<'a>(
        &'a self,
        counts: &[u32],
        height: usize,
        wire: &WireWeights,
        components: &[E],
        mu: &[E; 16],
        point: &[E],
    ) -> (BooleanClaim<E>, Option<OpeningClaim<'a>>) {
        let equality = super::profile::span!("Verify residual equality prefix");
        let rows = self
            .components
            .iter()
            .enumerate()
            .filter(|&(c, m)| counts[c] != 0 && m.height == height)
            .map(|(_, m)| m.residual_rows)
            .max()
            .unwrap_or(0);
        let source = Arc::new(wire.prefix(rows));
        drop(equality);
        let _span = super::profile::span!("Verify residual transpose");
        let (mut weights, mut coefficients, mut constant) = (Vec::new(), Vec::new(), ZERO);
        let mut boundary = false;
        for (c, maps) in self.components.iter().enumerate() {
            if counts[c] == 0 || maps.height != height {
                weights.push(Vec::new());
                coefficients.push(None);
                continue;
            }
            let _component = super::profile::span!("Verify output component", component_id = c);
            let matrix = super::profile::span!("Verify residual matrix");
            weights.push(
                maps.output_state
                    .transpose(&source, components[c], maps.state_width),
            );
            let affine = components[c] * maps.output_state.affine(&source);
            coefficients.push(Some(Coefficients::Rows {
                map: &maps.output_witness,
                source: source.clone(),
                scale: components[c],
            }));
            boundary |= !maps.output_witness.columns.is_empty();
            drop(matrix);
            let _factor = super::profile::span!("Verify residual suppression");
            constant += affine * active_weight(mu, point, counts[c] as usize, ONE);
        }
        let opening = boundary.then(|| {
            let instances =
                boolean_instances(mu, point, counts, |c| coefficients[c].is_some(), ONE);
            OpeningClaim {
                value: ZERO,
                coefficients,
                instances,
            }
        });
        (
            BooleanClaim {
                value: constant,
                mu: *mu,
                point: point.to_vec(),
                weights,
            },
            opening,
        )
    }

    pub(crate) fn initial<'a>(
        &'a self,
        claim: BooleanClaim<E>,
        counts: &[u32],
    ) -> OpeningClaim<'a> {
        self.initial_shared(claim, counts, None)
    }

    pub(crate) fn initial_shared<'a>(
        &'a self,
        mut claim: BooleanClaim<E>,
        counts: &[u32],
        shared: Option<&crate::gkr_layout::SharedKeccak>,
    ) -> OpeningClaim<'a> {
        if let Some(shared) = shared {
            let source = claim.weights[shared.first()].clone();
            for component in shared.components() {
                claim.weights[component] = source.clone();
            }
        }
        let _span = super::profile::span!("Verify initial transpose");
        let mut value = claim.value;
        let mut coefficients = Vec::new();
        for (c, (maps, source)) in self.components.iter().zip(claim.weights).enumerate() {
            let map = &maps.initial;
            let matrix = super::profile::span!("Verify initial matrix");
            let affine = if source.is_empty() {
                ZERO
            } else {
                map.affine(&source)
            };
            coefficients.push((!source.is_empty()).then(|| Coefficients::Rows {
                map,
                source: Arc::new(source),
                scale: ONE,
            }));
            drop(matrix);
            let _factor = super::profile::span!("Verify initial suppression");
            let factor = shared
                .and_then(|p| {
                    p.member(c)
                        .map(|m| p.active_member(m, &claim.mu, &claim.point, ONE))
                })
                .unwrap_or_else(|| active_weight(&claim.mu, &claim.point, counts[c] as usize, ONE));
            value += affine * factor;
        }
        let mut instances = boolean_instances(
            &claim.mu,
            &claim.point,
            counts,
            |c| coefficients[c].is_some(),
            ONE,
        );
        if let Some(shared) = shared {
            for member in &shared.members {
                instances[member.component] =
                    shared.instance_weight(member, &claim.mu, &claim.point, ONE);
            }
        }
        OpeningClaim {
            value,
            coefficients,
            instances,
        }
    }
}

/// Adapt the synthetic dense coefficient oracles in the prover's unit tests
/// to the production sparse evaluator. There is no dense verifier path.
#[cfg(all(test, feature = "prover"))]
pub(crate) fn reduce_dense(
    transcript: &mut crate::transcript::ProofTranscript,
    claims: &[crate::witness_claim::WitnessClaim<E>],
    layout: &Layout,
) -> crate::Result<crate::claims::SliceClaim> {
    let maps = claims
        .iter()
        .map(|claim| {
            claim
                .weights
                .iter()
                .map(|row| {
                    Columns::from_edges((0..row.len()).map(|i| (i, i)).collect(), Vec::new())
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let claims = claims
        .iter()
        .zip(&maps)
        .map(|(claim, maps)| OpeningClaim {
            value: claim.value,
            instances: claim.instances.clone(),
            coefficients: claim
                .weights
                .iter()
                .zip(maps)
                .map(|(row, map)| {
                    (!row.is_empty()).then(|| Coefficients::Rows {
                        map,
                        source: Arc::new(row.clone()),
                        scale: ONE,
                    })
                })
                .collect(),
        })
        .collect::<Vec<_>>();
    super::multiclaim::reduce(transcript, &claims, layout)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::description::{Layer, ProgramLayout, WordSource};
    use crate::{Digest, Statement};

    fn field(i: usize) -> E {
        E::new((31 * i + 17) as u64, (19 * i + 7) as u64)
    }

    #[test]
    fn sparse_columns_match_dense_affine_adjoint_and_padded_word_contractions() {
        let rows = (0..31)
            .map(|i| {
                let mut terms = vec![(101 * i % 2368) as u32, ((19 * i + 31) % 2368) as u32];
                if i % 3 == 0 {
                    terms.extend([17, 17]);
                }
                AffineBit {
                    constant: i % 5 == 0,
                    terms,
                }
            })
            .collect::<Vec<_>>();
        let source = (0..rows.len()).map(field).collect::<Vec<_>>();
        let scale = field(91);
        let map = Columns::new(&rows, 0..2368, true);
        let mut dense = vec![ZERO; 2368];
        let affine = crate::boolean::pullback(&rows, &source, scale, &mut dense);
        assert_eq!(affine, scale * map.affine(&source));
        assert_eq!(dense, map.transpose(&source, scale, 2368));
        for variables in [6, 9, 15] {
            let point = (0..variables).map(|i| field(i + 101)).collect::<Vec<_>>();
            let full = eq_kernel(&point);
            let query = WordQuery::new(&point);
            assert!(query.low.len() <= 256);
            let mut actual = [ZERO; 64];
            map.accumulate(&source, &query, scale, &mut actual);
            let mut expected = [ZERO; 64];
            for (j, &coefficient) in dense.iter().enumerate() {
                expected[j % 64] += full[j / 64] * coefficient;
            }
            assert_eq!(actual, expected);
        }
    }

    fn component(id: u64, words: u32, sources: Vec<WordSource>) -> Component {
        let tuple = [
            vec![WordSource::Constant(0), WordSource::Constant(id)],
            sources,
        ]
        .concat();
        Component {
            relation: Default::default(),
            witness_words: words,
            initial: vec![AffineBit::wire(0)],
            layers: vec![Layer {
                left: vec![AffineBit::wire(0)],
                right: vec![AffineBit::constant(true)],
                add: vec![AffineBit::default()],
            }],
            residual: vec![AffineBit::wire(0).xor(AffineBit::wire(1))],
            left: if id == 0 { vec![] } else { vec![tuple.clone()] },
            right: vec![tuple],
        }
    }

    #[test]
    fn deferred_tuple_words_match_bit_expansion_for_affine_maps_and_changing_counts() {
        let sources = vec![
            WordSource::Witness(5),
            WordSource::Witness(0),
            WordSource::Affine(vec![
                AffineBit {
                    constant: true,
                    terms: vec![1, 65, 383],
                },
                AffineBit {
                    constant: false,
                    terms: vec![7, 7, 128],
                },
                AffineBit::default(),
                AffineBit::constant(true),
            ]),
            WordSource::Constant(0xfedc_ba98_7654_3210),
            WordSource::Witness(5),
        ];
        let program = Program {
            version: crate::PROTOCOL_VERSION,
            entry: 0,
            components: vec![component(0, 6, sources.clone()), component(1, 6, sources)],
        };
        let prepared = PreparedBoundaryMaps::new(&program);
        let layouts = ProgramLayout::new(&program).unwrap();
        for counts in [[1, 0], [1, 17], [1, 513]] {
            let statement = Statement {
                counts: counts.to_vec(),
                public_input: vec![],
                initial_ram: vec![],
                final_ram: vec![],
                read_once: vec![],
                log_inv_rate: 1,
            };
            let layout = layouts.layout(&statement).unwrap();
            let claims = SelectionClaims {
                point: (0..layout.product.variables)
                    .map(|i| field(101 + i))
                    .collect(),
                values: [field(201), field(202)],
                gamma: (0..layout.tuple_words).map(|i| field(301 + i)).collect(),
            };
            let actual = prepared.selection(&counts, &layout, &claims, field(401));
            let expected = super::super::linear::selection_form(
                &program,
                &counts,
                &layout,
                &claims,
                field(401),
                ONE,
                |v| E::from(crate::K(v)),
            );
            assert_eq!(actual.value, expected.value);
            let point = (0..layout.x - 6 + 3)
                .map(|i| field(501 + i))
                .collect::<Vec<_>>();
            let query = WordQuery::new(&point);
            let full = eq_kernel(&point);
            for (c, row) in expected.weights.iter().enumerate() {
                let mut result = [ZERO; 64];
                let mut packed = ZERO;
                let scale = field(601 + c);
                if let Some(coefficients) = &actual.coefficients[c] {
                    coefficients.accumulate(&query, scale, &mut result, &mut packed);
                    let instance = (0..layout.y).map(|i| field(701 + i)).collect::<Vec<_>>();
                    assert_eq!(
                        actual.instances[c].evaluate(&instance, ONE),
                        expected.instances[c].evaluate(&instance, ONE)
                    );
                }
                for (b, value) in result.iter_mut().enumerate() {
                    *value += packed * E::from(crate::K(1 << b));
                }
                let mut oracle = [ZERO; 64];
                for (j, &coefficient) in row.iter().enumerate() {
                    oracle[j % 64] += scale * full[j / 64] * coefficient;
                }
                assert_eq!(result, oracle);
            }
        }
    }

    #[test]
    fn a_single_referenced_bit_at_a_huge_input_offset_needs_no_input_width_array() {
        let mut c = component(0, 1 << 26, vec![WordSource::Witness((1 << 26) - 1)]);
        c.initial = vec![AffineBit {
            constant: true,
            terms: vec![u32::MAX - 1],
        }];
        c.residual = vec![AffineBit {
            constant: true,
            terms: vec![0, u32::MAX],
        }];
        let program = Program {
            version: crate::PROTOCOL_VERSION,
            entry: 0,
            components: vec![c],
        };
        let _verifier = crate::Verifier::new(&program, Digest([93; 32])).unwrap();
        let prepared = PreparedBoundaryMaps::new(&program);
        assert_eq!(prepared.components[0].initial.columns.len(), 1);
        assert_eq!(prepared.components[0].initial.rows.len(), 1);
        assert_eq!(prepared.components[0].output_witness.columns.len(), 1);
        let claim = BooleanClaim {
            value: ZERO,
            weights: vec![vec![field(7)]],
            point: vec![],
            mu: std::array::from_fn(|i| if i == 0 { ONE } else { ZERO }),
        };
        let opening = prepared.initial(claim, &[1]);
        let point = (0..26).map(field).collect::<Vec<_>>();
        let query = WordQuery::new(&point);
        assert_eq!(query.low.len(), 256);
        let mut result = [ZERO; 64];
        let mut packed = ZERO;
        opening.coefficients[0].as_ref().unwrap().accumulate(
            &query,
            field(11),
            &mut result,
            &mut packed,
        );
        let expected = field(11) * field(7) * eq_index(&point, (1 << 26) - 1, ONE);
        assert_eq!(result[62], expected);
        assert_eq!(result.iter().filter(|&&v| v != ZERO).count(), 1);
        assert_eq!(opening.value, field(7));
        assert_eq!(packed, ZERO);
    }
}

#[cfg(all(test, feature = "flock"))]
#[test]
fn mapped_word_query_uses_dense_rank_and_zero_for_excluded_words() {
    let point = [E::new(17, 31), E::new(41, 53)];
    let query = WordQuery::new(&point);
    let mapping = [0, usize::MAX, 2, usize::MAX, 1];
    let mapped = query.mapped(&mapping);
    for (word, &rank) in mapping.iter().enumerate() {
        assert_eq!(
            mapped.at(word),
            if rank == usize::MAX {
                ZERO
            } else {
                eq_index(&point, rank, ONE)
            }
        );
    }
    assert_eq!(mapped.at(999), ZERO);
}
