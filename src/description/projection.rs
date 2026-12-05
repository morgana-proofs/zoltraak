//! Split a bitwise affine word into whole-word XORs and genuinely bitwise inputs.
use super::WordSource;
use std::collections::BTreeMap;

pub(crate) struct Projection {
    pub constant: u64,
    pub whole: Vec<u32>,
    pub bits: Vec<(u32, u64)>, // source bit, output mask
}
impl Projection {
    pub fn new(word: &WordSource) -> Self {
        let mut p = Self {
            constant: 0,
            whole: vec![],
            bits: vec![],
        };
        match word {
            WordSource::Constant(c) => p.constant = *c,
            WordSource::Witness(i) => p.whole.push(*i),
            WordSource::Affine(rows) => {
                let mut maps = BTreeMap::<u32, [u64; 64]>::new();
                for (out, row) in rows.iter().enumerate() {
                    let mask = 1u64 << out;
                    if row.constant {
                        p.constant ^= mask;
                    }
                    for &i in &row.terms {
                        maps.entry(i / 64).or_insert([0; 64])[(i % 64) as usize] ^= mask;
                    }
                }
                for (i, lanes) in maps {
                    if lanes.iter().enumerate().all(|(j, &v)| v == 1u64 << j) {
                        p.whole.push(i);
                    } else {
                        p.bits.extend(
                            lanes
                                .into_iter()
                                .enumerate()
                                .filter(|(_, v)| *v != 0)
                                .map(|(j, v)| (i * 64 + j as u32, v)),
                        );
                    }
                }
            }
        }
        p
    }
    /// Mixed local coordinates contain Boolean lanes followed by native words.
    pub fn terms(&self, bit_words: u32, pos: impl Fn(u32) -> u32, mut push: impl FnMut(u32, u64)) {
        for &id in &self.whole {
            let i = pos(id);
            if i < bit_words {
                for lane in 0..64 {
                    push(i * 64 + lane, 1 << lane);
                }
            } else {
                push(bit_words * 64 + (i - bit_words), 1);
            }
        }
        for &(bit, mask) in &self.bits {
            let i = pos(bit / 64);
            debug_assert!(i < bit_words);
            push(i * 64 + bit % 64, mask);
        }
    }
}
