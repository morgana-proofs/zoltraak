//! Lower ordinary RCS calls and component rows into the fixed program tensor.
use super::*;
use crate::description::{Relation, WordSource};
use shape::log;
impl Program {
    /// Construct a verification key directly from an authored matrix graph.
    pub fn from_graph(
        shape: ProgramShape,
        graph: crate::recursive_tensor::Description,
        root: crate::recursive_tensor::NodeId,
    ) -> Result<Self> {
        let matrices = Matrices::from_description(&shape, graph, root)?;
        Ok(Self { shape, matrices })
    }

    /// Append the reusable word reconstruction tensor on an interleaved source axis.
    /// At source index `2 * bit`, its entry is the corresponding F64 basis element.
    /// Odd indices, including the affine selector, are zero. Place this tensor at
    /// source block `word` with a scaled patch to encode a field coefficient on that word.
    pub fn word_promotion(
        description: &mut crate::recursive_tensor::Description,
        source_axis: usize,
    ) -> Result<crate::recursive_tensor::NodeId> {
        use crate::recursive_tensor::Patch;
        let rank = description.rank();
        if source_axis >= rank {
            return Err(crate::Error::Description(
                "word promotion source axis".into(),
            ));
        }
        let one = description.scalar(E::ONE);
        let mut shape = vec![0; rank];
        shape[source_axis] = 1;
        let mut tensor = description.tensor(shape.clone(), vec![Patch::new(one, vec![0; rank])])?;
        for bit in 0..6 {
            shape[source_axis] += 1;
            let mut high = vec![0; rank];
            high[source_axis] = 1;
            tensor = description.tensor(
                shape.clone(),
                vec![
                    Patch::new(tensor, vec![0; rank]),
                    Patch::scaled(tensor, high, E::new(super::tiling::basis_power(bit), 0)),
                ],
            )?;
        }
        Ok(tensor)
    }

    /// Compile the RCS relations and ports into the program's matrix graph.
    pub fn from_rcs(rcs: &crate::Program, profile: Profile) -> Result<Self> {
        SparseProgram::from_rcs(rcs, profile)?.compile()
    }

    /// Compile with one Boolean source column per committed bit, including native operands.
    pub fn from_rcs_bits(rcs: &crate::Program, profile: Profile) -> Result<Self> {
        SparseProgram::from_rcs_bits(rcs, profile)?.compile()
    }
}

impl SparseProgram {
    pub(crate) fn shape(&self) -> ProgramShape {
        ProgramShape {
            profile: self.profile,
            entry: self.entry,
            input_bits: self.input_bits,
            output_bits: self.output_bits,
            tuple_words: self.tuple_words,
            components: self.components.clone(),
        }
    }

    fn validate(&self) -> Result<()> {
        let shape = self.shape();
        shape.validate()?;
        shape.validate_entries(&self.tensor)
    }

    /// Consume the sparse construction input. Only the graph and protocol shape form the key.
    pub fn compile(self) -> Result<Program> {
        let shape = self.shape();
        let matrices = Matrices::compile(&shape, &self.tensor, &self.subcircuits)?;
        Ok(Program { shape, matrices })
    }

    /// Lower every committed source word through its 64 Boolean coordinates.
    /// Native field multiplication gates keep their field-valued operands.
    pub fn from_rcs_bits(rcs: &crate::Program, profile: Profile) -> Result<Self> {
        let mut program = Self::from_rcs(rcs, profile)?;
        let mut tensor = Vec::new();
        for entry in &program.tensor {
            let component = &program.components[entry.component as usize];
            let Some(column) = entry.column else {
                tensor.push(*entry);
                continue;
            };
            if component.view_at(u64::from(column)) == View::Bit {
                tensor.push(*entry);
                continue;
            }
            let prefix = component.boolean_words.unwrap_or(0);
            let word = prefix + (column - prefix * 64);
            let start = word
                .checked_mul(64)
                .ok_or(crate::Error::Statement("bit-view source width"))?;
            let coefficient = E::new(entry.coefficient[0], entry.coefficient[1]);
            for bit in 0..64 {
                let value = coefficient * E::new(1u64 << bit, 0);
                let mut expanded = *entry;
                expanded.column = Some(
                    start
                        .checked_add(bit)
                        .ok_or(crate::Error::Statement("bit-view source width"))?,
                );
                expanded.coefficient = [value.c0, value.c1];
                tensor.push(expanded);
            }
        }
        let mut width = 0u64;
        for (component, source) in program.components.iter_mut().zip(&rcs.components) {
            width = width.max(if component.keccak {
                (keccak::OUTPUT + keccak::BITS) as u64
            } else {
                u64::from(source.witness_words) * 64
            });
            component.view = View::Bit;
            component.boolean_words = None;
        }
        program.input_bits = u8::try_from(log(width))
            .map_err(|_| crate::Error::Statement("bit-view source width"))?;
        program.tensor = tensor;
        // Native suffix boxes may align only after the mixed prefix's logical
        // coordinate shift. Uniform bit coordinates use physical word alignment.
        program.subcircuits.retain(|(_, block)| {
            let Some(words) = 1u64.checked_shl(u32::from(block.log_words)) else {
                return true;
            };
            u64::from(block.first_word).is_multiple_of(words)
        });
        program.validate()?;
        Ok(program)
    }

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
                                return Err(crate::Error::Description(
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
            subcircuits: rcs
                .components
                .iter()
                .enumerate()
                .flat_map(|(component, source)| {
                    source
                        .subcircuits
                        .iter()
                        .cloned()
                        .map(move |block| (component as u32, block))
                })
                .collect(),
        };
        p.validate()?;
        Ok(p)
    }
}
