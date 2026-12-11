//! One physical frame per logical component. Shared words are bit-addressable.
//! Native rows read them through basis-weighted linear forms.
use super::{Checks, Definition, Kernel, Source, Word};
use crate::{
    Component, E, Result,
    description::{
        AffineBit, FieldAffine, FieldRow, Layer, Relation, Tuple, WordSource,
        projection::Projection,
    },
    dsl::field::Expr,
};
use WordSource::{Constant, Witness};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub struct CompiledComponent {
    pub component: Component,
    pub kernel: Kernel,
}

fn bit_columns(rows: &Layer) -> impl Iterator<Item = u32> + '_ {
    rows.left
        .iter()
        .chain(&rows.right)
        .chain(&rows.add)
        .flat_map(|r| r.terms.iter().map(|i| i / 64))
}
fn field_columns(rows: &[FieldRow]) -> impl Iterator<Item = u32> + '_ {
    rows.iter()
        .flatten()
        .flat_map(|form| form.terms.iter().map(|&(i, _)| i))
}
fn direct_word(e: &FieldAffine) -> Option<WordSource> {
    match (e.constant, e.terms.as_slice()) {
        ([v, 0], []) => Some(Constant(v)),
        ([0, 0], &[(i, [1, 0])]) => Some(Witness(i)),
        _ => None,
    }
}
impl Checks {
    fn bit_source(&self, w: Word) -> WordSource {
        match w.0 {
            Source::Constant(c) => Constant(c),
            Source::Register(i) => {
                let b = &self.bindings[i as usize];
                if b.unsigned_bits == 64 {
                    b.bits.clone()
                } else {
                    WordSource::Affine((0..b.unsigned_bits).map(|i| b.bits.bit(i.into())).collect())
                }
            }
        }
    }
    fn native_projection(&self, i: u32) -> Projection {
        let source = if self.bindings[i as usize].bind_bits {
            self.bit_source(Word::slot(i as usize))
        } else {
            Witness(i)
        };
        Projection::new(&source)
    }
    fn native_source(&mut self, w: Word, copies: &mut BTreeSet<u32>) -> WordSource {
        let form = self.native_word(w);
        if let Some(s) = direct_word(&form.0) {
            return s;
        }
        let i = w.register() as u32;
        if copies.insert(i) {
            self.fields.push([
                FieldAffine::default(),
                FieldAffine::default(),
                form.add(&Expr::word(&Witness(i))).0,
            ]);
        }
        Witness(i)
    }
}

fn project_field(
    form: &FieldAffine,
    projections: &HashMap<u32, Projection>,
    prefix: u32,
    pos: &HashMap<u32, u32>,
) -> FieldAffine {
    let [a, b] = form.constant;
    let mut constant = E::new(a, b);
    let mut terms = BTreeMap::<u32, E>::new();
    for &(i, [lo, hi]) in &form.terms {
        let weight = E::new(lo, hi);
        let scale = |v| {
            if v == 1 {
                weight
            } else {
                E::new(v, 0) * weight
            }
        };
        let projection = &projections[&i];
        if projection.constant != 0 {
            constant += scale(projection.constant);
        }
        projection.terms(
            prefix,
            |i| pos[&i],
            |column, v| *terms.entry(column).or_default() += scale(v),
        );
    }
    FieldAffine {
        constant: [constant.c0, constant.c1],
        terms: terms
            .into_iter()
            .filter(|(_, w)| *w != crate::transcript::ZERO)
            .map(|(i, w)| (i, [w.c0, w.c1]))
            .collect(),
    }
}

impl Definition {
    /// Allocate exactly one component ID and one packed witness per visit.
    pub fn compile(
        mut self,
        id: u32,
        callees: &[Option<(usize, usize)>],
    ) -> Result<CompiledComponent> {
        self.body.link_calls(callees)?;
        let Self {
            body,
            outputs,
            callable,
        } = self;
        let super::Builder {
            origin,
            inputs,
            code,
            mut checks,
            subcircuit_blocks,
            ..
        } = body;
        if callable {
            let mut receipt = vec![Word::constant(0), Word::constant(id.into())];
            receipt.extend((0..inputs).map(Word::slot));
            receipt.extend_from_slice(&outputs);
            checks.right.insert(0, receipt);
        }
        let logical = [
            std::mem::take(&mut checks.left),
            std::mem::take(&mut checks.right),
        ];
        let native_regs = field_columns(&checks.fields).collect::<BTreeSet<_>>();
        let derived = |i: u32| checks.bindings[i as usize].bind_bits;
        let use_bits = subcircuit_blocks.iter().any(|block| block.bit_view)
            || checks.fields.is_empty()
            || !checks.boolean.left.is_empty()
            || native_regs.iter().copied().any(derived)
            || logical.iter().flatten().flatten().any(|&w| {
                checks
                    .native_word(w)
                    .0
                    .terms
                    .iter()
                    .any(|&(i, _)| derived(i))
            });
        let mixed = use_bits && !checks.fields.is_empty();
        let mut copied = BTreeSet::new();
        let mut ports = logical.map(|side| {
            side.into_iter()
                .map(|t| {
                    t.into_iter()
                        .map(|w| {
                            if use_bits {
                                checks.bit_source(w)
                            } else {
                                checks.native_source(w, &mut copied)
                            }
                        })
                        .collect::<Tuple>()
                })
                .collect::<Vec<_>>()
        });
        let mut bits = bit_columns(&checks.boolean).collect::<BTreeSet<_>>();
        let mut words = BTreeSet::new();
        let mut include = |p: &Projection| {
            bits.extend(p.bits.iter().map(|(i, _)| i / 64));
            words.extend(&p.whole);
        };
        for s in ports.iter().flatten().flatten() {
            include(&Projection::new(s));
        }
        let mut projections = HashMap::new();
        if mixed {
            for i in native_regs {
                let p = checks.native_projection(i);
                include(&p);
                projections.insert(i, p);
            }
        } else if !use_bits {
            words.extend(field_columns(&checks.fields));
        }
        let mut registers = checks.bindings.len();
        for block in &subcircuit_blocks {
            let range = block.words.start as u32..block.words.end as u32;
            if block.bit_view || (use_bits && !mixed) || bits.range(range).next().is_some() {
                bits.extend(block.words.clone().map(|i| i as u32));
            } else {
                words.extend(block.words.clone().map(|i| i as u32));
            }
        }
        let mut bit_words = bits.len() as u32;
        let columns: Vec<u32> = if !subcircuit_blocks.is_empty() {
            let mut columns = Vec::new();
            let mut cursor = 0u32;
            for block in subcircuit_blocks
                .iter()
                .filter(|block| bits.contains(&(block.words.start as u32)))
            {
                columns.extend(bits.range(cursor..block.words.start as u32).copied());
                let end = columns.len().next_multiple_of(block.words.len());
                while columns.len() < end {
                    // New registers start at zero and are never matrix inputs.
                    columns.push(registers as u32);
                    registers += 1;
                }
                columns.extend(block.words.clone().map(|i| i as u32));
                cursor = block.words.end as u32;
            }
            columns.extend(bits.range(cursor..).copied());
            bit_words = columns.len() as u32;
            let native: BTreeSet<_> = words.difference(&bits).copied().collect();
            let mut cursor = 0u32;
            for block in subcircuit_blocks
                .iter()
                .filter(|block| native.contains(&(block.words.start as u32)))
            {
                columns.extend(native.range(cursor..block.words.start as u32).copied());
                let logical = columns.len() + 63 * bit_words as usize;
                let padding = logical.next_multiple_of(block.words.len()) - logical;
                for _ in 0..padding {
                    columns.push(registers as u32);
                    registers += 1;
                }
                columns.extend(block.words.clone().map(|i| i as u32));
                cursor = block.words.end as u32;
            }
            columns.extend(native.range(cursor..).copied());
            columns
        } else if mixed {
            bits.iter()
                .copied()
                .chain(words.difference(&bits).copied())
                .collect()
        } else {
            bits.union(&words).copied().collect()
        };
        let pos: HashMap<_, _> = columns.iter().copied().zip(0u32..).collect();
        let remap = |b: &mut AffineBit| {
            for i in &mut b.terms {
                *i = pos[&(*i / 64)] * 64 + *i % 64;
            }
        };
        for b in checks
            .boolean
            .left
            .iter_mut()
            .chain(&mut checks.boolean.right)
            .chain(&mut checks.boolean.add)
        {
            remap(b);
        }
        for s in ports.iter_mut().flatten().flatten() {
            match s {
                Witness(i) => *i = pos[i],
                WordSource::Affine(rows) => rows.iter_mut().for_each(remap),
                Constant(_) => {}
            }
        }
        let relation = if mixed {
            for form in checks.fields.iter_mut().flatten() {
                *form = project_field(form, &projections, bit_words, &pos);
            }
            Relation::MixedR1cs {
                boolean_words: bit_words,
                constraints: checks.boolean,
                rows: checks.fields,
            }
        } else if use_bits {
            Relation::R1cs {
                constraints: checks.boolean,
            }
        } else {
            for form in checks.fields.iter_mut().flatten() {
                for (i, _) in &mut form.terms {
                    *i = pos[i];
                }
            }
            Relation::FieldR1cs {
                rows: checks.fields,
            }
        };
        let [left, right] = ports;
        let component = Component {
            subcircuits: subcircuit_blocks
                .iter()
                .map(|block| {
                    let rows = |r: &std::ops::Range<usize>| (r.start as u32, r.len().ilog2() as u8);
                    crate::description::SubcircuitBlock {
                        first_word: pos[&(block.words.start as u32)],
                        log_words: block.words.len().ilog2() as u8,
                        bit_rows: block.bit_rows.as_ref().map(rows),
                        field_rows: block.field_rows.as_ref().map(rows),
                    }
                })
                .collect(),
            witness_words: columns.len().max(1) as u32,
            relation,
            left,
            right,
        };
        let mut kernel = Kernel {
            origin,
            inputs,
            registers,
            code,
            outputs,
            callable,
            id,
            identity_projection: !columns.is_empty()
                && columns.len() == checks.bindings.len()
                && columns.iter().copied().eq(0..columns.len() as u32),
            columns: columns.into_iter().map(|i| i as usize).collect(),
        };
        kernel.prune();
        Ok(CompiledComponent { component, kernel })
    }
}
