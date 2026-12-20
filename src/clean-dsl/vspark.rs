//! Optional lowering of a description to shared matrices. All positions here
//! are bit offsets. Inside a sum they are relative to the enclosing block.

use super::{Bag, Description, Direction, Domain, Instruction, Layout};
use crate::{EXTENSION_BITS, K};
use bitvec::{order::Lsb0, view::BitView};
use std::collections::{BTreeMap, HashMap};

#[derive(Debug)]
pub struct VSpark {
    pub matrices: Vec<Matrix>,
    /// A, B, C, A', B', C', L, R. All eight take the physical w as input.
    pub targets: [Target; 8],
}

#[derive(Debug)]
pub struct Target {
    pub constant: Vec<u8>,
    pub terms: Vec<Term>,
}

/// XOR the indicated matrix applied at `source` into `target`.
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Term {
    pub source: usize,
    pub target: usize,
    pub matrix: usize,
}

#[derive(Debug, PartialEq, Eq, Hash)]
pub enum Matrix {
    /// Multiply a base-field word by x^k.
    MulPower(u32),
    Binary {
        rows: usize,
        columns: Box<[u64]>,
    },
    Sum {
        rows: usize,
        cols: usize,
        terms: Vec<Term>,
    },
}

#[derive(Default)]
struct Dictionary(HashMap<Matrix, usize>);

impl Dictionary {
    fn intern(&mut self, matrix: Matrix) -> usize {
        let id = self.0.len();
        *self.0.entry(matrix).or_insert(id)
    }

    fn leaf(&mut self, rows: usize, cols: usize, columns: &[u64; 64]) -> usize {
        // The image of 1 determines the only candidate. Check the whole basis.
        let c = K(columns[0]);
        if rows == 64
            && cols == 64
            && columns
                .iter()
                .enumerate()
                .all(|(i, &v)| (c * K(1 << i)).0 == v)
        {
            let mut mask = c.0;
            let mut terms = Vec::new();
            while mask != 0 {
                let matrix = self.intern(Matrix::MulPower(mask.trailing_zeros()));
                terms.push(Term {
                    source: 0,
                    target: 0,
                    matrix,
                });
                mask &= mask - 1;
            }
            if terms.len() == 1 {
                return terms[0].matrix;
            }
            return self.intern(Matrix::Sum { rows, cols, terms });
        }
        self.intern(Matrix::Binary {
            rows,
            columns: columns[..cols].into(),
        })
    }
}

// Each leaf has a path from its enclosing component bag down to a base word.
type Region = (usize, usize); // physical start, bit length
type Paths = HashMap<usize, Vec<Region>>;

fn paths(bags: &[Bag], mut at: usize, path: &mut Vec<Region>, out: &mut Paths) {
    for bag in bags {
        let size = bag.bits();
        let push = path.last() != Some(&(at, size));
        if push {
            path.push((at, size));
        }
        match bag {
            Bag::Scope { children, .. } => paths(children, at, path, out),
            Bag::Leaf { .. } => {
                for word in (at..at + size).step_by(64) {
                    let mut full = path.clone();
                    if size > 64 {
                        full.push((word, 64));
                    }
                    out.insert(word, full);
                }
            }
        }
        if push {
            path.pop();
        }
        at += size;
    }
}

// Insert only nonzero pairs. If one path ends first, keep its leaf fixed
// while descending the other. The dictionary never sees absolute positions.
#[derive(Default)]
struct Blocks {
    children: BTreeMap<(Region, Region), Blocks>,
    leaf: Option<usize>,
}

impl Blocks {
    fn insert(&mut self, src: &[Region], dst: &[Region], matrix: usize) {
        let mut node = self;
        for i in 0..src.len().max(dst.len()) {
            let pair = (src[i.min(src.len() - 1)], dst[i.min(dst.len() - 1)]);
            node = node.children.entry(pair).or_default();
        }
        node.leaf = Some(matrix);
    }

    fn terms(self, x: usize, y: usize, dict: &mut Dictionary) -> Vec<Term> {
        self.children
            .into_iter()
            .map(|(((s, cols), (t, rows)), child)| {
                let matrix = child.leaf.unwrap_or_else(|| {
                    let terms = child.terms(s, t, dict);
                    dict.intern(Matrix::Sum { rows, cols, terms })
                });
                Term {
                    source: s - x,
                    target: t - y,
                    matrix,
                }
            })
            .collect()
    }
}

#[derive(Clone, Default)]
struct Row {
    constant: bool,
    // Source word start -> mask of contributing bits.
    words: BTreeMap<usize, u64>,
}

impl Row {
    fn add(&mut self, other: &Self) {
        self.constant ^= other.constant;
        for (&word, &mask) in &other.words {
            let v = self.words.entry(word).or_default();
            *v ^= mask;
            if *v == 0 {
                self.words.remove(&word);
            }
        }
    }
}

type Tiles = BTreeMap<(usize, usize), [u64; 64]>;

impl Layout {
    // (register bit, physical word start, bit within the word)
    fn coordinates(
        &self,
        slot: usize,
        offset: usize,
        bits: usize,
    ) -> impl Iterator<Item = (usize, usize, usize)> {
        self.moves(slot, bits).flat_map(move |(src, dst)| {
            src.enumerate()
                .map(move |(i, b)| (offset * 8 + b, dst.start + i / 64 * 64, i % 64))
        })
    }
}

impl Description {
    /// Propagate sparse affine rows from fresh witness allocations to targets.
    /// This pass is independent of witness generation and runs only on request.
    pub fn vspark(&self) -> VSpark {
        use Instruction::*;
        let mut rows = HashMap::<usize, Row>::new();
        let mut tiles: [Tiles; 8] = Default::default();
        let mut bias: [Vec<u8>; 8] =
            std::array::from_fn(|i| vec![0; self.layout.bits[i + 1].div_ceil(8)]);
        for op in self.instructions() {
            let (slot, bits, channel, offsets): (_, _, usize, &[usize]) = match op {
                NewWitness { slot, offset, bits } => {
                    for (reg, word, bit) in self.layout.coordinates(*slot, *offset, *bits) {
                        rows.entry(reg).or_default().words.insert(word, 1 << bit);
                    }
                    continue;
                }
                SplitWitness {
                    offset,
                    output,
                    bits,
                } => {
                    if *bits <= 8 {
                        for i in 0..*bits {
                            let h = bits / 2;
                            rows.insert(
                                (output + i / h) * 8 + i % h,
                                rows[&(offset * 8 + i)].clone(),
                            );
                        }
                    }
                    continue;
                }
                JoinTerminal {
                    halves,
                    offset,
                    bits,
                } => {
                    let h = bits / 2;
                    for i in 0..*bits {
                        rows.insert(offset * 8 + i, rows[&(halves[i / h] * 8 + i % h)].clone());
                    }
                    continue;
                }
                Affine(map) => {
                    let Some(first) = map.outputs.first() else {
                        continue;
                    };
                    let mut result = vec![Row::default(); map.constant.len() * 8];
                    for bit in map.constant.view_bits::<Lsb0>().iter_ones() {
                        result[bit].constant = true;
                    }
                    let inputs = map.inputs.iter().cloned().flatten();
                    for (input, col) in inputs.zip(&map.columns) {
                        let row = &rows[&input];
                        for bit in col.view_bits::<Lsb0>().iter_ones() {
                            result[bit].add(row);
                        }
                    }
                    rows.extend((first.start..).zip(result));
                    continue;
                }
                AssertF128Mult { slot, offsets } => (*slot, EXTENSION_BITS, 0, offsets),
                AssertAnd {
                    slot,
                    bits,
                    offsets,
                } => (*slot, *bits, 3, offsets),
                Port {
                    slot,
                    direction,
                    offset,
                    bits,
                } => (
                    *slot,
                    *bits,
                    if *direction == Direction::Send { 6 } else { 7 },
                    std::slice::from_ref(offset),
                ),
            };
            for (ch, &offset) in (channel..).zip(offsets) {
                for (reg, dst, j) in self.layout.coordinates(slot, offset, bits) {
                    let row = &rows[&reg];
                    bias[ch].view_bits_mut::<Lsb0>().set(dst + j, row.constant);
                    for (&src, &mask) in &row.words {
                        let cols = tiles[ch].entry((src, dst)).or_insert([0; 64]);
                        let mut mask = mask;
                        while mask != 0 {
                            cols[mask.trailing_zeros() as usize] |= 1 << j;
                            mask &= mask - 1;
                        }
                    }
                }
            }
        }

        let mut dict = Dictionary::default();
        let indices = [
            Domain::Witness,
            Domain::Field,
            Domain::And,
            Domain::Send,
            Domain::Receive,
        ]
        .map(|d| {
            let mut out = Paths::new();
            paths(self.layout.bags(d), 0, &mut Vec::new(), &mut out);
            out
        });
        let targets = std::array::from_fn(|i| {
            let mut blocks = Blocks::default();
            let dst = &indices[[1, 1, 1, 2, 2, 2, 3, 4][i]];
            for ((s, t), columns) in std::mem::take(&mut tiles[i]) {
                let (x, y) = (&indices[0][&s], &dst[&t]);
                let id = dict.leaf(y.last().unwrap().1, x.last().unwrap().1, &columns);
                blocks.insert(x, y, id);
            }
            Target {
                constant: std::mem::take(&mut bias[i]),
                terms: blocks.terms(0, 0, &mut dict),
            }
        });
        let mut entries = dict.0.into_iter().collect::<Vec<_>>();
        entries.sort_unstable_by_key(|v| v.1);
        VSpark {
            matrices: entries.into_iter().map(|v| v.0).collect(),
            targets,
        }
    }
}
