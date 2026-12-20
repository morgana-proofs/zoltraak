//! Bind operation results to Rust locals in declaration order.
use super::{Builder, Direction, Layout, Operation, Shape, Step};
use crate::{EXTENSION_BITS, Error, Result};
use std::{collections::BTreeMap, fmt::Write};

// Layout::bits and Witness::into_buffers use this same order.
const CHANNELS: [&str; 9] = [
    "w", "a", "b", "c", "a_prime", "b_prime", "c_prime", "l", "r",
];

#[derive(Default)]
pub(super) struct Emitter {
    definitions: BTreeMap<&'static str, &'static str>,
    body: String,
    conflict: Option<&'static str>,
}

impl Builder {
    /// Emit `witness(input) -> WitnessBuffers` and `witness_into(input, &mut out)`.
    /// Each channel is an exact-size byte array. The latter form lets callers
    /// reuse storage for large components. Both forms zero all padding.
    /// User-supplied operation bodies control their own allocations.
    /// Splits and joins require `bytemuck` with `must_cast` and `min_const_generics`.
    /// GF(2^64) arithmetic uses `zoltraak-witness-runtime` with `field` or `fast-field`.
    pub fn emit_rust(&self) -> Result<String> {
        let layout = self.alloc.layout();
        let mut e = Emitter::default();
        e.mask(0, self.input_bits);
        for step in &self.steps {
            match *step {
                Step::Witness {
                    slot,
                    value,
                    offset,
                } => {
                    let (src, n) = (value.offset, value.bytes());
                    writeln!(e.body, "    let v{offset}_{n} = v{src}_{n};").unwrap();
                    e.write(layout, slot, 0, offset, value.bits);
                }
                Step::Constant { wire, ref bytes } => {
                    let (offset, n) = (wire.offset, bytes.len());
                    writeln!(e.body, "    let v{offset}_{n}: [u8; {n}] = {bytes:?};").unwrap();
                }
                Step::Call { ref call, .. } => call.emit(&mut e),
                Step::Split { source, output } => {
                    let (offset, bytes) = (source.offset, source.bytes());
                    if bytes == 1 {
                        let h = source.bits / 2;
                        let hi = output + 1;
                        let mask = (1 << h) - 1;
                        writeln!(e.body, "    let [v{output}_1, v{hi}_1] = [[v{offset}_1[0] & {mask}], [v{offset}_1[0] >> {h}]];").unwrap();
                        continue;
                    }
                    let h = bytes / 2;
                    let hi = offset + h;
                    writeln!(e.body, "    let [v{offset}_{h}, v{hi}_{h}]: [[u8; {h}]; 2] = bytemuck::must_cast(v{offset}_{bytes});").unwrap();
                }
                Step::Join {
                    halves: [lo, hi],
                    offset,
                    bits,
                } => {
                    if bits <= 8 {
                        let h = bits / 2;
                        writeln!(
                            e.body,
                            "    let v{offset}_1: [u8; 1] = [v{lo}_1[0] | (v{hi}_1[0] << {h})];"
                        )
                        .unwrap();
                        continue;
                    }
                    let bytes = bits / 8;
                    let h = bytes / 2;
                    writeln!(e.body, "    let v{offset}_{bytes}: [u8; {bytes}] = bytemuck::must_cast([v{lo}_{h}, v{hi}_{h}]);").unwrap();
                }
                Step::AndAdvice {
                    operands: [a, b],
                    offset,
                    bytes: n,
                } => {
                    writeln!(e.body, "    let v{offset}_{n}: [u8; {n}] = std::array::from_fn(|i| v{a}_{n}[i] & v{b}_{n}[i]);").unwrap();
                }
                Step::F128Mult { slot, offsets } => {
                    for (i, offset) in offsets.into_iter().enumerate() {
                        e.write(layout, slot, 1 + i, offset, EXTENSION_BITS);
                    }
                }
                Step::And {
                    slot,
                    offsets,
                    bits,
                } => {
                    for (i, offset) in offsets.into_iter().enumerate() {
                        e.write(layout, slot, 4 + i, offset, bits);
                    }
                }
                Step::Port {
                    slot,
                    direction,
                    target,
                } => {
                    let channel = match direction {
                        Direction::Send => 7,
                        Direction::Receive => 8,
                    };
                    e.write(layout, slot, channel, target.offset, target.bits);
                }
            }
        }
        if let Some(name) = e.conflict {
            return Err(Error::Description(format!(
                "conflicting operation definitions for {name}"
            )));
        }
        let mut code = String::from("mod ops {\n");
        for source in e.definitions.values() {
            writeln!(code, "    #[inline(always)] pub(super) {source}").unwrap();
        }
        code.push_str("}\n");
        emit_buffers(&mut code, layout, self.input_bits.div_ceil(8));
        code.push_str(&e.body);
        code.push_str("}\n");
        Ok(code)
    }
}

fn emit_buffers(code: &mut String, layout: &Layout, input_bytes: usize) {
    let fields = CHANNELS.into_iter().zip(layout.bits.map(|n| n.div_ceil(8)));
    code.push_str("pub struct WitnessBuffers {\n");
    for (field, size) in fields.clone() {
        writeln!(code, "    pub {field}: [u8; {size}],").unwrap();
    }
    code.push_str("}\nimpl WitnessBuffers {\n    pub const ZERO: Self = Self {\n");
    for (field, size) in fields {
        writeln!(code, "        {field}: [0; {size}],").unwrap();
    }
    code.push_str("    };\n    pub fn as_buffers(&self) -> [&[u8]; 9] {\n        [");
    for field in CHANNELS {
        write!(code, "&self.{field}, ").unwrap();
    }
    code.push_str("]\n    }\n}\n");
    writeln!(
        code,
        "impl core::ops::Index<usize> for WitnessBuffers {{
    type Output = [u8];
    fn index(&self, i: usize) -> &[u8] {{ self.as_buffers()[i] }}
}}
#[inline(always)]
pub fn witness(input: [u8; {input_bytes}]) -> WitnessBuffers {{
    let mut out = WitnessBuffers::ZERO;
    witness_into(input, &mut out);
    out
}}
#[inline(always)]
pub fn witness_into(v0_{input_bytes}: [u8; {input_bytes}], out: &mut WitnessBuffers) {{"
    )
    .unwrap();
    // Bit-level writes can share the last byte. Clear it before the first
    // write so unused high bits are zero even when the caller reuses storage.
    for (field, bits) in CHANNELS.into_iter().zip(layout.bits) {
        if !bits.is_multiple_of(8) {
            writeln!(code, "    out.{field}[{}] = 0;", bits / 8).unwrap();
        }
    }
}

impl Emitter {
    pub(super) fn call<I: Shape, O: Shape>(
        &mut self,
        op: &Operation<I, O>,
        args: String,
        outputs: String,
    ) {
        let key = op.name.strip_prefix("r#").unwrap_or(op.name);
        if self
            .definitions
            .insert(key, op.source)
            .is_some_and(|s| s != op.source)
        {
            self.conflict = Some(key);
        }
        let mut name = op.name.to_owned();
        if !op.parameters.is_empty() {
            let args: Vec<_> = op.parameters.iter().map(u64::to_string).collect();
            write!(name, "::<{}>", args.join(", ")).unwrap();
        }
        writeln!(self.body, "    let {outputs} = ops::{name}{args};").unwrap();
    }

    pub(super) fn mask(&mut self, offset: usize, bits: usize) {
        if !bits.is_multiple_of(8) {
            let name = format!("v{offset}_{}", bits.div_ceil(8));
            let last = bits / 8;
            let mask = (1 << (bits % 8)) - 1;
            writeln!(
                self.body,
                "    let mut {name} = {name};\n    {name}[{last}] &= {mask};"
            )
            .unwrap();
        }
    }

    fn write(&mut self, layout: &Layout, slot: usize, channel: usize, offset: usize, bits: usize) {
        let bytes = bits.div_ceil(8);
        let field = CHANNELS[channel];
        for (src, dst) in layout.moves(slot, bits) {
            if let Some((from, to)) = Layout::byte_ranges(&src, &dst, bits) {
                writeln!(
                    self.body,
                    "    out.{field}[{to:?}].copy_from_slice(&v{offset}_{bytes}[{from:?}]);"
                )
                .unwrap();
                // A sub-word value owns a single padded slot. Its last source
                // byte is already masked, so only whole padding bytes remain.
                let padding = super::cell_bits(bits).div_ceil(8) - bytes;
                if padding != 0 {
                    let range = to.end..to.end + padding;
                    writeln!(self.body, "    out.{field}[{range:?}].fill(0);").unwrap();
                }
            } else {
                // A remaining 1, 2 or 4 bit part is aligned within one byte.
                // Keep writes visible to the optimizer when out is discarded.
                let (i, shift) = (src.start / 8, src.start % 8);
                let (j, at) = (dst.start / 8, dst.start % 8);
                assert!(shift + src.len() <= 8 && at + dst.len() <= 8);
                let mask = (1u8 << src.len()) - 1;
                let keep = !(mask << at);
                writeln!(self.body, "    out.{field}[{j}] = (out.{field}[{j}] & {keep}) | (((v{offset}_{bytes}[{i}] >> {shift}) & {mask}) << {at});").unwrap();
            }
        }
    }
}
