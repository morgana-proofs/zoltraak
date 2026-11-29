//! Version 4: quadratic Boolean layers, affine boundaries, and word selection maps.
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

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WordSource {
    Witness(u32),
    Constant(u64),
}

/// Tuple words are combined with independently sampled challenges.
pub type Tuple = Vec<WordSource>;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Component {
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
impl OperationBlock {
    pub fn variables(self) -> usize {
        self.port_vars + self.instance_vars
    }
}

fn product_layout(program: &Program, counts: &[u32]) -> Result<ProductLayout> {
    let active = program
        .components
        .iter()
        .zip(counts)
        .enumerate()
        .filter_map(|(c, (component, &count))| {
            let ports = component.left.len().max(component.right.len());
            (count != 0 && ports != 0).then(|| (c, ceil_log(ports), ceil_log(count as usize)))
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
    pub fn digest(&self) -> Result<Digest> {
        let mut bytes = b"rcs/program/v4\0".to_vec();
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
            if c.witness_words == 0
                || c.layers.is_empty()
                || c.initial.is_empty()
                || c.residual.is_empty()
            {
                return Err(bad("empty component"));
            }
            let witness_bits = c.witness_words as usize * 64;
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
            for port in c.left.iter().chain(&c.right) {
                if port.is_empty()
                    || port
                        .iter()
                        .any(|s| matches!(s, WordSource::Witness(i) if *i >= c.witness_words))
                {
                    return Err(bad("selection matrix index"));
                }
            }
        }
        Ok(())
    }

    pub fn layout(&self, statement: &Statement) -> Result<Layout> {
        self.validate()?;
        let fail = |s| Error::Statement(s);
        if statement.counts.len() != self.components.len()
            || statement.counts[self.entry as usize] == 0
        {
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
            .map(|(c, &n)| c.left.len() as u128 * n as u128)
            .sum();
        let right: u128 = self
            .components
            .iter()
            .zip(&statement.counts)
            .map(|(c, &n)| c.right.len() as u128 * n as u128)
            .sum();
        if left + 1 + statement.read_once.len() as u128 != right {
            return Err(fail("tuple cardinalities"));
        }
        let max_bits = self
            .components
            .iter()
            .flat_map(|c| {
                [
                    c.witness_words as usize * 64,
                    c.initial.len(),
                    c.residual.len(),
                ]
                .into_iter()
                .chain(c.layers.iter().map(|l| l.left.len()))
            })
            .max()
            .unwrap();
        let x = ceil_log(max_bits).max(6);
        let y = ceil_log(statement.counts.iter().copied().max().unwrap() as usize);
        let z = ceil_log(self.components.len());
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
                    (c.witness_words as usize)
                        .checked_mul(count as usize)
                        .ok_or(fail("witness size"))?,
                )
                .ok_or(fail("witness size"))?;
        }
        let stack_log = ceil_log(words).max(leanvm_verifier::MIN_STACKED_LOG);
        if stack_log > leanvm_verifier::MAX_STACKED_LOG {
            return Err(fail("commitment size"));
        }
        let tuple_words = self
            .components
            .iter()
            .flat_map(|c| c.left.iter().chain(&c.right))
            .map(Vec::len)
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
        Ok(Layout {
            x,
            y,
            z,
            product,
            depth: self
                .components
                .iter()
                .map(|c| c.layers.len())
                .max()
                .unwrap(),
            tuple_words,
            stack_log,
            words,
            offsets,
        })
    }
}

impl Statement {
    pub fn digest(&self) -> Result<Digest> {
        let mut bytes = b"rcs/statement/v4\0".to_vec();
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
