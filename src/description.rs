//! Version 10: shared Keccak cores, adaptive native heights and dyadic witness blocks.
//! JSON is the interchange format; serializing this structure is canonical.

use crate::{Digest, Error, Result};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AffineBit {
    pub constant: bool,
    pub terms: Vec<u32>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Layer {
    pub left: Vec<AffineBit>,
    pub right: Vec<AffineBit>,
    pub add: Vec<AffineBit>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WordSource {
    Witness(u32),
    Constant(u64),
    /// Little-endian output bits. Omitted high bits are zero.
    Affine(Vec<AffineBit>),
}

impl WordSource {
    pub fn bit(&self, bit: usize) -> AffineBit {
        match self {
            Self::Witness(word) => AffineBit::wire(64 * word + bit as u32),
            Self::Constant(value) => AffineBit::constant(value >> bit & 1 != 0),
            Self::Affine(rows) => rows.get(bit).cloned().unwrap_or_default(),
        }
    }

    /// Evaluate the public map, useful to construct tuple arguments in a host program.
    pub fn evaluate(&self, words: &[u64]) -> u64 {
        match self {
            Self::Witness(word) => words[*word as usize],
            Self::Constant(value) => *value,
            Self::Affine(rows) => rows.iter().enumerate().fold(0, |out, (b, row)| {
                let value = row.terms.iter().fold(row.constant, |value, &i| {
                    value ^ (words[i as usize / 64] >> (i % 64) & 1 != 0)
                });
                out | (u64::from(value) << b)
            }),
        }
    }
}

/// Tuple words are combined with independently sampled challenges.
pub type Tuple = Vec<WordSource>;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Component {
    /// The exact local relation. The default uses the explicit quadratic layers.
    #[serde(default, skip_serializing_if = "LocalRelation::is_quadratic")]
    pub relation: LocalRelation,
    pub witness_words: u32,
    /// Affine map from committed witness bits to the first working state.
    pub initial: Vec<AffineBit>,
    pub layers: Vec<Layer>,
    /// Zero constraints on the concatenation [final state, committed witness].
    pub residual: Vec<AffineBit>,
    /// Calls and produced RAM states.
    pub left: Vec<Tuple>,
    /// Component inputs and consumed RAM states.
    pub right: Vec<Tuple>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LocalRelation {
    #[default]
    Quadratic,
    /// Compact Keccak-f[1600] with a shared short-message formatter and input
    /// difference, constant pin and zero padding. Intermediate states are implicit.
    KeccakF1600,
}

impl LocalRelation {
    fn is_quadratic(&self) -> bool {
        *self == Self::Quadratic
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Program {
    pub version: u32,
    pub entry: u32,
    pub components: Vec<Component>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Statement {
    pub counts: Vec<u32>,
    pub public_input: Vec<u64>,
    pub initial_ram: Vec<Vec<u64>>,
    /// Empty means all-zero final memory, with the initial cells' word widths.
    pub final_ram: Vec<Vec<u64>>,
    /// Address-indexed public cells, each consumed exactly once by a flag=2 port.
    pub read_once: Vec<Vec<u64>>,
    pub log_inv_rate: u32,
}

#[derive(Clone, Debug)]
pub struct Layout {
    pub x: usize,
    pub y: usize,
    pub z: usize,
    pub product: ProductLayout,
    pub depth: usize,
    pub tuple_words: usize,
    pub stack_log: usize,
    pub words: usize,
    pub offsets: Vec<usize>,
    /// Exact standard Keccak prefixes, checked once during program preparation.
    pub keccak: Vec<bool>,
    pub gkr: crate::gkr_layout::GkrLayout,
}

/// Statement-independent dimensions of a validated program.
#[derive(Clone, Debug)]
pub(crate) struct ProgramLayout {
    entry: usize,
    x: usize,
    z: usize,
    tuple_words: usize,
    components: Vec<ComponentLayout>,
    gkr: crate::gkr_layout::PreparedGkr,
}

#[derive(Clone, Debug)]
struct ComponentLayout {
    witness_words: usize,
    left: usize,
    right: usize,
    port_vars: usize,
    keccak: bool,
}

/// LeanVM's aligned largest-first block stacking, specialized to component ports.
#[derive(Clone, Debug, Default)]
pub struct ProductLayout {
    pub variables: usize,
    pub blocks: Vec<Option<OperationBlock>>,
}

#[derive(Clone, Copy, Debug)]
pub struct OperationBlock {
    pub offset: usize,
    pub port_vars: usize,
    pub instance_vars: usize,
}

/// One aligned interval in the largest-first dyadic partition of live instances.
#[derive(Clone, Copy, Debug)]
pub(crate) struct InstanceBlock {
    pub start: usize,
    pub variables: usize,
}
impl InstanceBlock {
    pub fn count(self) -> usize {
        1 << self.variables
    }
}

pub(crate) fn instance_blocks(count: usize) -> impl Iterator<Item = InstanceBlock> {
    let mut start = 0;
    std::iter::from_fn(move || {
        let remaining = count - start;
        if remaining == 0 {
            return None;
        }
        let variables = remaining.ilog2() as usize;
        let block = InstanceBlock { start, variables };
        start += block.count();
        Some(block)
    })
}
impl OperationBlock {
    pub fn variables(self) -> usize {
        self.port_vars + self.instance_vars
    }
}

fn product_layout(program: &ProgramLayout, counts: &[u32]) -> Result<ProductLayout> {
    let active = program
        .components
        .iter()
        .zip(counts)
        .enumerate()
        .filter_map(|(c, (component, &count))| {
            let ports = component.left.max(component.right);
            (count != 0 && ports != 0).then(|| (c, component.port_vars, ceil_log(count as usize)))
        })
        .collect::<Vec<_>>();
    let sizes = active.iter().map(|&(_, p, y)| p + y).collect::<Vec<_>>();
    if sizes.iter().any(|&h| h >= 63)
        || sizes.iter().map(|&h| 1u128 << h).sum::<u128>() >= 1u128 << 63
    {
        return Err(Error::Statement("operation dimension"));
    }
    let (offsets, variables) = leanvm_verifier::stack_offsets(&sizes);
    let mut blocks = vec![None; program.components.len()];
    for ((c, port_vars, instance_vars), offset) in active.into_iter().zip(offsets) {
        blocks[c] = Some(OperationBlock {
            offset: offset as usize,
            port_vars,
            instance_vars,
        });
    }
    Ok(ProductLayout { variables, blocks })
}

pub(crate) fn ceil_log(n: usize) -> usize {
    if n <= 1 {
        0
    } else {
        (n - 1).ilog2() as usize + 1
    }
}

impl Program {
    pub fn to_json(&self) -> Result<String> {
        Ok(serde_json::to_string(self)?)
    }
    pub fn from_json(s: &str) -> Result<Self> {
        let p: Self = serde_json::from_str(s)?;
        p.validate()?;
        Ok(p)
    }
    /// Optional content-derived program domain for offline tooling.
    /// Proving and verification take an explicit precomputed domain instead.
    pub fn digest(&self) -> Result<Digest> {
        let mut bytes = b"rcs/program/v10\0".to_vec();
        bytes.extend(self.to_json()?.bytes());
        Ok(Digest(keccak256::hash(&bytes)))
    }

    pub fn validate(&self) -> Result<()> {
        let bad = |s: &str| Error::Description(s.into());
        if self.version != crate::PROTOCOL_VERSION
            || self.components.is_empty()
            || self.entry as usize >= self.components.len()
        {
            return Err(bad("version, components, or entry"));
        }
        for c in &self.components {
            let witness_bits = c.witness_words as usize * 64;
            if c.relation == LocalRelation::KeccakF1600 {
                #[cfg(not(feature = "flock"))]
                return Err(bad("Keccak relation requires the Flock backend"));
                #[cfg(feature = "flock")]
                if witness_bits != crate::programs::keccak_flock::WORDS * 64
                    || !c.initial.is_empty()
                    || !c.layers.is_empty()
                    || !c.residual.is_empty()
                {
                    return Err(bad("compact Keccak geometry"));
                }
            } else {
                if c.witness_words == 0
                    || c.layers.is_empty()
                    || c.initial.is_empty()
                    || c.residual.is_empty()
                {
                    return Err(bad("empty component"));
                }
                if c.initial
                    .iter()
                    .any(|row| row.terms.iter().any(|&i| i as usize >= witness_bits))
                {
                    return Err(bad("initial matrix index"));
                }
                let mut width = c.initial.len();
                for layer in &c.layers {
                    if layer.left.is_empty()
                        || layer.left.len() != layer.right.len()
                        || layer.left.len() != layer.add.len()
                    {
                        return Err(bad("quadratic layer dimensions"));
                    }
                    for row in layer.left.iter().chain(&layer.right).chain(&layer.add) {
                        if row.terms.iter().any(|&i| i as usize >= width) {
                            return Err(bad("matrix index"));
                        }
                    }
                    width = layer.left.len();
                }
                if c.residual.iter().any(|row| {
                    row.terms
                        .iter()
                        .any(|&i| i as usize >= width + witness_bits)
                }) {
                    return Err(bad("residual matrix index"));
                }
            }
            for port in c.left.iter().chain(&c.right) {
                if port.is_empty()
                    || port.iter().any(|s| match s {
                        WordSource::Witness(i) => *i >= c.witness_words,
                        WordSource::Constant(_) => false,
                        WordSource::Affine(rows) => {
                            rows.len() > 64
                                || rows.iter().any(|row| {
                                    row.terms.iter().any(|&i| i as usize >= witness_bits)
                                })
                        }
                    })
                {
                    return Err(bad("selection matrix index"));
                }
            }
        }
        Ok(())
    }
}

impl ProgramLayout {
    pub(crate) fn new(program: &Program) -> Result<Self> {
        program.validate()?;
        let max_bits = program
            .components
            .iter()
            .map(|c| c.witness_words as usize * 64)
            .max()
            .unwrap();
        Ok(Self {
            gkr: crate::gkr_layout::PreparedGkr::new(program),
            entry: program.entry as usize,
            x: ceil_log(max_bits).max(6),
            z: ceil_log(program.components.len()),
            tuple_words: program
                .components
                .iter()
                .flat_map(|c| c.left.iter().chain(&c.right))
                .map(Vec::len)
                .max()
                .unwrap_or(0),
            components: program
                .components
                .iter()
                .map(|c| ComponentLayout {
                    witness_words: c.witness_words as usize,
                    left: c.left.len(),
                    right: c.right.len(),
                    port_vars: ceil_log(c.left.len().max(c.right.len())),
                    keccak: crate::programs::keccak::has_standard_prefix(c),
                })
                .collect(),
        })
    }

    pub(crate) fn layout(&self, statement: &Statement) -> Result<Layout> {
        let fail = |s| Error::Statement(s);
        if statement.counts.len() != self.components.len() || statement.counts[self.entry] == 0 {
            return Err(fail("component counts"));
        }
        if !(1..=4).contains(&statement.log_inv_rate) {
            return Err(fail("PCS rate"));
        }
        if !statement.final_ram.is_empty()
            && (statement.final_ram.len() != statement.initial_ram.len()
                || statement
                    .initial_ram
                    .iter()
                    .zip(&statement.final_ram)
                    .any(|(a, b)| a.len() != b.len()))
        {
            return Err(fail("final RAM shape"));
        }
        if statement.initial_ram.len() > u32::MAX as usize {
            return Err(fail("RAM address width"));
        }
        let left: u128 = self
            .components
            .iter()
            .zip(&statement.counts)
            .map(|(c, &n)| c.left as u128 * n as u128)
            .sum();
        let right: u128 = self
            .components
            .iter()
            .zip(&statement.counts)
            .map(|(c, &n)| c.right as u128 * n as u128)
            .sum();
        if left + 1 + statement.read_once.len() as u128 != right {
            return Err(fail("tuple cardinalities"));
        }
        let x = self.x;
        let y = ceil_log(statement.counts.iter().copied().max().unwrap() as usize);
        let z = self.z;
        let product = product_layout(self, &statement.counts)?;
        if x + y + z >= 63 {
            return Err(fail("oracle dimension"));
        }
        let mut words = 0usize;
        let mut offsets = Vec::with_capacity(self.components.len());
        for (c, &count) in self.components.iter().zip(&statement.counts) {
            offsets.push(words);
            words = words
                .checked_add(
                    c.witness_words
                        .checked_mul(count as usize)
                        .ok_or(fail("witness size"))?,
                )
                .ok_or(fail("witness size"))?;
        }
        let stack_log = ceil_log(words).max(leanvm_verifier::MIN_STACKED_LOG);
        if stack_log > leanvm_verifier::MAX_STACKED_LOG {
            return Err(fail("commitment size"));
        }
        let tuple_words = std::iter::once(self.tuple_words)
            .chain(std::iter::once(statement.public_input.len() + 2))
            .chain(
                statement
                    .initial_ram
                    .iter()
                    .chain(&statement.read_once)
                    .map(|c| c.len() + 2),
            )
            .max()
            .unwrap();
        let gkr = self.gkr.layout(&statement.counts);
        if gkr.layers.iter().any(|s| s.x + s.y + s.z >= 63)
            || gkr.outputs.iter().flatten().any(|s| s.x + y + s.z >= 63)
        {
            return Err(fail("GKR dimension"));
        }
        Ok(Layout {
            x,
            y,
            z,
            product,
            depth: gkr.layers.len(),
            tuple_words,
            stack_log,
            words,
            offsets,
            keccak: self.components.iter().map(|c| c.keccak).collect(),
            gkr,
        })
    }
}

impl Statement {
    pub fn digest(&self) -> Result<Digest> {
        let mut bytes = b"rcs/statement/v10\0".to_vec();
        bytes.extend(serde_json::to_vec(self)?);
        Ok(Digest(keccak256::hash(&bytes)))
    }
}

impl Layout {
    pub fn bit_vars(&self) -> usize {
        self.x + self.y + self.z
    }
    pub fn word_vars(&self) -> usize {
        self.bit_vars() - 6
    }
    pub fn operation_vars(&self) -> usize {
        self.product.variables
    }
}

/// Bind the checks backend while keeping the shared program description format.
pub(crate) fn proof_domain(digest: Digest) -> Digest {
    #[cfg(feature = "flock")]
    {
        let mut domain = b"rcs/proof/v10/flock-port-oracle-a\0".to_vec();
        domain.extend(digest.0);
        Digest(keccak256::hash(&domain))
    }
    #[cfg(not(feature = "flock"))]
    digest
}
