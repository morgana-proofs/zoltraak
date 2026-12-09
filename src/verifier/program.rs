//! Lower ordinary RCS calls and component rows into the fixed program tensor.
use crate::Result;
use super::*;
use crate::description::{Relation, WordSource};
use shape::log;
impl Program {
    /// The dedicated Keccak relation uses the ordinary 50-word call ABI.
    /// Other Boolean and native components retain their existing rows and ports.
    pub fn from_rcs(rcs: &crate::Program, profile: Profile) -> Result<Self> {
        rcs.validate()?;
        let tuple_words = rcs
            .components
            .iter()
            .flat_map(|c| c.left.iter().chain(&c.right))
            .map(Vec::len)
            .max()
            .unwrap_or(2)
            .max(2);
        let word_bits = log(tuple_words as u64);
        let mut components = Vec::new();
        let mut tensor = Vec::new();
        let mut max_input = 0;
        let mut max_output = 0;
        for (id, c) in rcs.components.iter().enumerate() {
            let view = if matches!(c.relation, Relation::FieldR1cs { .. }) {
                View::Word
            } else {
                View::Bit
            };
            let slots = [c.left.len() as u32, c.right.len() as u32];
            let keccak = c.is_keccak();
            let boolean_words = match c.relation {
                Relation::MixedR1cs { boolean_words, .. } => Some(boolean_words),
                _ => None,
            };
            components.push(Component {
                view,
                boolean_words,
                slots,
                keccak,
            });
            max_output = max_output.max((slots[0].max(slots[1]) as usize) << word_bits);
            if keccak {
                max_input = max_input.max(keccak::OUTPUT + keccak::BITS);
                continue;
            }
            let width = boolean_words.map_or_else(
                || c.witness_words as usize * if view == View::Bit { 64 } else { 1 },
                |n| n as usize * 64 + (c.witness_words - n) as usize,
            );
            max_input = max_input.max(width);
            let mut emit = |channel, row: usize, column, coefficient| {
                if coefficient != [0; 2] {
                    tensor.push(Entry {
                        channel,
                        row: row as u32,
                        column,
                        component: id as u32,
                        coefficient,
                    });
                }
            };
            if let Some(layer) = c.local_r1cs() {
                max_output = max_output.max(layer.left.len());
                for (ch, rows) in [
                    (Channel::BitA, &layer.left),
                    (Channel::BitB, &layer.right),
                    (Channel::BitC, &layer.add),
                ] {
                    for (j, r) in rows.iter().enumerate() {
                        if r.constant {
                            emit(ch, j, None, [1, 0]);
                        }
                        for &i in &r.terms {
                            emit(ch, j, Some(i), [1, 0]);
                        }
                    }
                }
            }
            if let Relation::FieldR1cs { rows } | Relation::MixedR1cs { rows, .. } = &c.relation {
                max_output = max_output.max(rows.len());
                for (j, row) in rows.iter().enumerate() {
                    for (ch, r) in [Channel::A, Channel::B, Channel::C].into_iter().zip(row) {
                        emit(ch, j, None, r.constant);
                        for &(i, coeff) in &r.terms {
                            emit(ch, j, Some(i), coeff);
                        }
                    }
                }
            }
            for (ch, side) in [(Channel::Left, &c.left), (Channel::Right, &c.right)] {
                for (j, tuple) in side.iter().enumerate() {
                    for (i, source) in tuple.iter().enumerate() {
                        let row = (j << word_bits) + i;
                        if let Some(prefix) = boolean_words {
                            let p = crate::description::projection::Projection::new(source);
                            p.terms(prefix, |i| i, |col, w| emit(ch, row, Some(col), [w, 0]));
                            emit(ch, row, None, [p.constant, 0]);
                            continue;
                        }
                        match (view, source) {
                            (_, WordSource::Constant(v)) => emit(ch, row, None, [*v, 0]),
                            (View::Word, WordSource::Witness(col)) => {
                                emit(ch, row, Some(*col), [1, 0])
                            }
                            (View::Word, WordSource::Affine(_)) => {
                                return Err(crate::Error::description_must_not_happen(
                                    "bitwise tuple map on a native word component".into(),
                                ));
                            }
                            (View::Bit, _) => {
                                let mut affine = 0;
                                for b in 0..64 {
                                    let bit = source.bit(b);
                                    affine ^= u64::from(bit.constant) << b;
                                    for col in bit.terms {
                                        emit(ch, row, Some(col), [1 << b, 0]);
                                    }
                                }
                                emit(ch, row, None, [affine, 0]);
                            }
                        }
                    }
                }
            }
        }
        let p = Self {
            profile,
            entry: rcs.entry,
            input_bits: log(max_input as u64) as u8,
            output_bits: log(max_output as u64) as u8,
            tuple_words: tuple_words as u32,
            components,
            tensor,
        };
        if let std::ops::ControlFlow::Break(detail) = p.validate() {
            return Err(crate::Error::description_must_not_happen(detail.into()));
        }
        Ok(p)
    }
}
