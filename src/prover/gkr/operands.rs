//! Shared linear values with affine operand views. Pool positions 0 and 1 are the active mask and zero.

use super::{words, xor8};
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Copy)]
pub struct Operand {
    pub source: usize,
    pub constant: bool,
}

pub type Run = (usize, [usize; 2], [bool; 2]);

pub(super) struct Column {
    pub output: usize,
    pub sources: [[usize; 8]; 3],
    pub constants: [[bool; 8]; 3],
}
pub(super) struct ProductBatch {
    pub inputs: Vec<usize>,
    pub columns: Vec<Column>,
}

pub struct OperandLayout {
    /// Live quadratic outputs.
    pub gates: usize,
    /// Gate axis padded to whole Boolean words for the local sumcheck.
    pub width: usize,
    /// Shared-value axis, including the active mask and SIMD alignment.
    pub pool_width: usize,
    pub nodes: Vec<usize>,
    pub views: [Vec<Operand>; 3],
    pub runs: Vec<Run>,
    pub(super) cofactors: Vec<super::cofactors::Tile>,
    #[cfg_attr(not(target_feature = "gfni"), allow(dead_code))]
    pub(super) cycles: Vec<super::cofactors::CycleTile>,
    pub(super) product_batches: Vec<ProductBatch>,
    pub(super) cofactor_batches: Vec<super::batches::Batch>,
}

impl OperandLayout {
    pub(super) fn new(outputs: &[usize], constants: &[bool], zero: usize) -> Self {
        let live = outputs.len() / 3;
        let width = live.next_multiple_of(64);
        let mut nodes = Vec::new();
        let mut positions = HashMap::new();
        positions.insert(zero, 1);
        let views = std::array::from_fn(|side| {
            let mut view = vec![
                Operand {
                    source: 1,
                    constant: false
                };
                width
            ];
            for r in 0..live {
                let node = outputs[side * live + r];
                let source = *positions.entry(node).or_insert_with(|| {
                    let source = 64 + nodes.len();
                    nodes.push(node);
                    source
                });
                view[r] = Operand {
                    source,
                    constant: constants[side * live + r],
                };
            }
            view
        });
        let pool_width = (64 + nodes.len()).next_multiple_of(64);
        // Contiguous views stay vectorized in the donor's fused field kernel. Irregular views
        // form short runs, for which the same kernel has its scalar tail.
        let mut runs = Vec::new();
        let mut r = 0;
        while r < live {
            let source: [usize; 2] = std::array::from_fn(|side| views[side][r].source);
            let constant: [bool; 2] = std::array::from_fn(|side| views[side][r].constant);
            let mut len = 1;
            while r + len < live
                && (0..2).all(|side| {
                    views[side][r + len].source == source[side] + len
                        && views[side][r + len].constant == constant[side]
                })
            {
                len += 1;
            }
            runs.push((len, source, constant));
            r += len;
        }
        let (cofactors, cycles) = super::cofactors::compile(&views, pool_width);
        // In the AVX2 staged product each column is32 bytes. Keep adjacent
        // columns in one task so a dense staged cache line has one writer.
        // AVX-512 already stores a pair of rows together in64 bytes.
        const PRODUCT_COLUMNS: usize = if cfg!(all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "gfni",
            not(all(target_feature = "avx512f", target_feature = "avx512bw"))
        )) {
            2
        } else {
            1
        };
        let dependencies = (0..width / (8 * PRODUCT_COLUMNS))
            .map(|g| {
                views
                    .iter()
                    .flat_map(|v| &v[8 * PRODUCT_COLUMNS * g..8 * PRODUCT_COLUMNS * (g + 1)])
                    .map(|v| v.source / 8)
                    .filter(|&g| g != 0)
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect()
            })
            .collect::<Vec<_>>();
        let product_batches = super::batches::compile(&dependencies)
            .into_iter()
            .map(|batch| {
                let columns = batch
                    .operations
                    .iter()
                    .flat_map(|&group| group * PRODUCT_COLUMNS..(group + 1) * PRODUCT_COLUMNS)
                    .map(|op| {
                        let sources = std::array::from_fn(|side| {
                            std::array::from_fn(|k| {
                                let source = views[side][8 * op + k].source;
                                if source / 8 == 0 {
                                    source
                                } else {
                                    8 * (1 + batch.inputs.binary_search(&(source / 8)).unwrap())
                                        + source % 8
                                }
                            })
                        });
                        let constants = std::array::from_fn(|side| {
                            std::array::from_fn(|k| views[side][8 * op + k].constant)
                        });
                        Column {
                            output: op,
                            sources,
                            constants,
                        }
                    })
                    .collect();
                ProductBatch {
                    inputs: batch.inputs,
                    columns,
                }
            })
            .collect();
        let dependencies = cofactors
            .iter()
            .map(|tile| {
                std::iter::once(tile.pivot)
                    .chain(
                        tile.terms
                            .iter()
                            .flat_map(|edges| edges.iter().map(|e| e.other / 8)),
                    )
                    .filter(|&g| g != 0)
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect()
            })
            .collect::<Vec<_>>();
        let cofactor_batches = super::batches::compile(&dependencies);
        Self {
            gates: live,
            width,
            pool_width,
            nodes,
            views,
            runs,
            cofactors,
            cycles,
            product_batches,
            cofactor_batches,
        }
    }
    #[inline(always)]
    pub fn operand(&self, pool: &[u64], side: usize, j: usize) -> [u64; 8] {
        let view = self.views[side][j];
        let value = *words(pool, view.source);
        if view.constant {
            xor8(value, *words(pool, 0))
        } else {
            value
        }
    }
}
