//! Count-independent word implementations of small Boolean affine port maps.
use super::word_view::WordAccess;
use crate::Program;
use crate::description::{AffineBit, WordSource};
use primitives::field::F64;
use std::collections::BTreeMap;

#[derive(Clone)]
pub(super) struct BitWord {
    terms: Vec<(usize, u64, i8)>,
}
impl BitWord {
    fn compile(rows: &[AffineBit]) -> Option<(u64, Self)> {
        if rows.len() > 64 {
            return None;
        }
        let mut constant = 0;
        let mut terms = BTreeMap::new();
        for (b, row) in rows.iter().enumerate() {
            if row.constant {
                constant |= 1u64 << b;
            }
            for &input in &row.terms {
                let shift = b as i8 - (input % 64) as i8;
                *terms.entry((input as usize / 64, shift)).or_insert(0u64) ^= 1u64 << (input % 64);
            }
        }
        let terms = terms
            .into_iter()
            .filter_map(|((word, shift), mask)| (mask != 0).then_some((word, mask, shift)))
            .collect::<Vec<_>>();
        // Dense maps retain the existing vectorized Boolean projection. Small
        // word maps replace many field-weighted bit operations with <=8 shifts.
        (terms.len() <= 8).then_some((constant, Self { terms }))
    }
    pub fn evaluate<T: WordAccess + Copy>(&self, words: T) -> F64 {
        F64(self.terms.iter().fold(0, |out, &(word, mask, shift)| {
            let v = words.word(word).0 & mask;
            out ^ if shift >= 0 {
                v << (shift as u32)
            } else {
                v >> ((-shift) as u32)
            }
        }))
    }
    pub fn evaluate4<T: WordAccess + Copy>(&self, words: &[T; 4]) -> [F64; 4] {
        let mut out = [0; 4];
        for &(word, mask, shift) in &self.terms {
            for i in 0..4 {
                let v = words[i].word(word).0 & mask;
                out[i] ^= if shift >= 0 {
                    v << shift as u32
                } else {
                    v >> (-shift) as u32
                };
            }
        }
        out.map(F64)
    }
}

pub(super) enum Source {
    Linear { constant: u64, words: Vec<usize> },
    Bits { constant: u64, index: usize },
}
pub(super) struct Prepared {
    sources: Vec<[Vec<Vec<Option<Source>>>; 2]>,
    extra: Vec<Vec<BitWord>>,
}
impl Prepared {
    pub fn new(program: &Program) -> Self {
        let mut extra = Vec::new();
        let sources = program
            .components
            .iter()
            .map(|c| {
                let mut maps = Vec::new();
                let sources = [&c.left, &c.right].map(|ports| {
                    ports
                        .iter()
                        .map(|tuple| {
                            tuple
                                .iter()
                                .map(|source| {
                                    let WordSource::Affine(rows) = source else {
                                        return None;
                                    };
                                    if let Some((constant, words)) =
                                        super::product::word_affine(rows)
                                    {
                                        return Some(Source::Linear { constant, words });
                                    }
                                    let (constant, map) = BitWord::compile(rows)?;
                                    if map.terms.is_empty() {
                                        return Some(Source::Linear {
                                            constant,
                                            words: Vec::new(),
                                        });
                                    }
                                    let index = c.witness_words as usize + maps.len();
                                    maps.push(map);
                                    Some(Source::Bits { constant, index })
                                })
                                .collect()
                        })
                        .collect()
                });
                extra.push(maps);
                sources
            })
            .collect();
        Self { sources, extra }
    }
    pub fn source(&self, c: usize, side: usize, port: usize, word: usize) -> Option<&Source> {
        self.sources[c][side][port][word].as_ref()
    }
    pub fn extra(&self, c: usize) -> &[BitWord] {
        &self.extra[c]
    }
}

#[cfg(test)]
#[test]
fn shift_mask_maps_match_bit_oracle_for_rotations_partial_words_and_duplicates() {
    for rotation in [0, 1, 17, 32, 63] {
        let rows = (0..64)
            .map(|b| AffineBit {
                constant: b % 3 == 0,
                terms: vec![
                    (b + rotation) % 64,
                    64 + b,
                    128 + ((b + 7) % 64),
                    128 + ((b + 7) % 64),
                ],
            })
            .collect::<Vec<_>>();
        let (constant, map) = BitWord::compile(&rows).unwrap();
        for seed in [0u64, 1, u64::MAX, 0x9e3779b97f4a7c15] {
            let words = [seed, seed.rotate_left(19), !seed].map(F64);
            let expected = rows.iter().enumerate().fold(0u64, |out, (b, row)| {
                let v = row.terms.iter().fold(row.constant, |v, &j| {
                    v ^ (words[j as usize / 64].0 >> (j % 64) & 1 != 0)
                });
                out | u64::from(v) << b
            });
            assert_eq!(constant ^ map.evaluate(&words).0, expected);
        }
    }
    for width in [0, 1, 7, 32, 63] {
        let rows = (0..width)
            .map(|b| AffineBit {
                constant: b % 3 == 0,
                terms: vec![64 + (b + 17) % 64],
            })
            .collect::<Vec<_>>();
        let (constant, map) = BitWord::compile(&rows).unwrap();
        let raw = [0, 0x9e3779b97f4a7c15];
        let source = WordSource::Affine(rows);
        assert_eq!(
            constant ^ map.evaluate(&raw.map(F64)).0,
            source.evaluate(&raw)
        );
        if width < 64 {
            assert_eq!((constant ^ map.evaluate(&raw.map(F64)).0) >> width, 0);
        }
    }
}
