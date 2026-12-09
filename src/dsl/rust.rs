//! Ahead-of-time Rust emission for bounded call trees. The stage interpreter handles
//! arbitrary depth. Both consume the same linked witness instructions and projections.
use super::{Bit, Instruction, Kernel, Program, Source, Word, WordOp};
use super::native::NativeDefinition;
use crate::{Error, Result};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

fn word(w: Word) -> String {
    match w.0 {
        Source::Constant(v) => format!("{v}u64"),
        Source::Register(i) => format!("r[{i}]"),
    }
}
fn bit(b: Bit) -> String {
    format!("(({} >> {}) & 1)", word(b.word), b.index)
}
fn field_form(a: &crate::description::FieldAffine, compact: bool) -> String {
    if compact && a.terms.len() > 8 {
        return format!("linear(&r, {:?}, &{:?})", a.constant, a.terms);
    }
    let limb = |j: usize| {
        let mut terms = vec![format!("{}u64", a.constant[j])];
        for &(i, c) in &a.terms {
            match c[j] {
                0 => {}
                1 => terms.push(format!("r[{i}]")),
                v => terms.push(format!(
                    "(zoltraak_witness::K(r[{i}]) * zoltraak_witness::K({v})).0"
                )),
            }
        }
        terms.join(" ^ ")
    };
    format!("zoltraak_witness::E::new({}, {})", limb(0), limb(1))
}
fn list<T>(values: &[T], render: impl Fn(&T) -> String) -> String {
    values.iter().map(render).collect::<Vec<_>>().join(", ")
}
fn expression(op: WordOp) -> String {
    match op {
        WordOp::Xor(a, b) => format!("{} ^ {}", word(a), word(b)),
        WordOp::And(a, b) => format!("{} & {}", word(a), word(b)),
        WordOp::Mask(b, w) => format!("0u64.wrapping_sub{} & {}", bit(b), word(w)),
        WordOp::Decode(w, mask) => format!("1u64 << ({} & {mask})", word(w)),
        WordOp::RotateLeft(w, n) => format!("{}.rotate_left({n})", word(w)),
        WordOp::Slice(w, n, mask) => format!("({} >> {n}) & {mask}", word(w)),
        WordOp::Add(a, b) => format!("{}.wrapping_add({})", word(a), word(b)),
        WordOp::Add32(a, b) => format!(
            "u64::from(({} as u32).wrapping_add({} as u32))",
            word(a),
            word(b)
        ),
        WordOp::Mul64(a, b) => format!(
            "(zoltraak_witness::K({}) * zoltraak_witness::K({})).0",
            word(a),
            word(b)
        ),
    }
}

fn compute_statement(
    op: &Instruction,
    external_calls: bool,
    advice_functions: &mut BTreeMap<&'static str, &'static str>,
) -> Result<String> {
    Ok(match op {
        Instruction::Field(f) => {
            let a = field_form(&f.a, external_calls);
            let v = match &f.op {
                super::affine::Op::Copy => a,
                super::affine::Op::Product(b) => {
                    format!("{a} * {}", field_form(b, external_calls))
                }
                super::affine::Op::Inverse => format!(
                    "{{ let x = {a}; if x == zoltraak_witness::E::new(0, 0) {{ return Err(zoltraak_witness::NativeError::ZeroInverse.into()); }} x.inv() }}"
                ),
            };
            format!(
                "let v = {v};\n    r[{:?}].copy_from_slice(&[v.c0, v.c1][..{}]);",
                f.out,
                f.out.len()
            )
        }
        &Instruction::Word(out, op) => format!("r[{out}] = {};", expression(op)),
        &Instruction::BitAnd(out, a, b) => format!(
            "r[{}] |= ({} & {}) << {};",
            out.word.register(),
            bit(a),
            bit(b),
            out.index
        ),
        Instruction::Pack(out, bits) => {
            let value = bits
                .iter()
                .enumerate()
                .map(|(i, &b)| format!("({} << {i})", bit(b)))
                .collect::<Vec<_>>()
                .join(" | ");
            format!(
                "r[{out}] = {};",
                if value.is_empty() { "0" } else { &value }
            )
        }
        Instruction::Lookup(out, index, table) => format!(
            "r[{out}] = {table:?}[{} as usize & {}];",
            word(*index),
            table.len() - 1
        ),
        Instruction::Mul128(out, a, b) => {
            let field = |v: &[Word; 2]| {
                format!("zoltraak_witness::E::new({})", list(v, |&w| word(w)))
            };
            format!(
                "let p = {} * {};\n    r[{out}..{}].copy_from_slice(&[p.c0, p.c1]);",
                field(a),
                field(b),
                out + 2
            )
        }
        Instruction::StaticAdvice(name, source, inputs, dest) => {
            let symbol = name.strip_prefix("r#").unwrap_or(name);
            if advice_functions.insert(symbol, source).is_some_and(|old| old != *source) {
                return Err(Error::description_must_not_happen(format!(
                    "conflicting static advice function {name}"
                )));
            }
            let args = list(inputs, |&w| word(w));
            format!(
                "let result = static_advice::{name}([{args}]);\n    r[{dest:?}].copy_from_slice(&result);"
            )
        }
        Instruction::Advice(..) | Instruction::Call(..) => unreachable!("host request"),
    })
}

impl Program {
    /// Emit the named, contiguous component kernels as Rust functions with fixed-size
    /// argument and result arrays. The destination crate depends on zoltraak-witness-runtime.
    /// Field kernels need its `field` or `fast-field` feature.
    /// Calls outside this group go to the host. Use for bounded-depth subtrees.
    pub fn rust_witness(&self, first: u32, names: &[&str]) -> Result<String> {
        let kernels = names
            .iter()
            .enumerate()
            .filter_map(|(offset, &symbol)| {
                let Some(id) = u32::try_from(offset).ok().and_then(|offset| first.checked_add(offset)) else {
                    return Some(Err(Error::must_not_happen(crate::ErrorPath::Witness, "DSL component ID")));
                };
                if self.natives.iter().any(|(target, _)| *target == id) {
                    return None;
                }
                Some(self.kernel(id).map(|kernel| (id, symbol, kernel)))
            })
            .collect::<Result<Vec<_>>>()?;
        emit_witness(&kernels, &self.natives, false)
    }
}

pub(crate) fn rust_recursive_witness(kernels: &[&Kernel]) -> Result<String> {
    let names: Vec<_> = kernels.iter().map(|k| format!("component_{}", k.id)).collect();
    let kernels: Vec<_> = kernels.iter().zip(&names)
        .map(|(&kernel, name)| (kernel.id, name.as_str(), kernel)).collect();
    emit_witness(&kernels, &[], true)
}

fn emit_witness(
    kernels: &[(u32, &str, &Kernel)],
    natives: &[(u32, NativeDefinition)],
    external_calls: bool,
) -> Result<String> {
    let name = |id: u32| {
        if external_calls {
            None
        } else {
            kernels.iter().find(|entry| entry.0 == id).map(|entry| entry.1)
        }
    };
    let mut text = String::from(
        "// @generated by Program::rust_witness from the linked word DSL.\nuse zoltraak_witness_runtime as zoltraak_witness;\nuse zoltraak_witness::NativeHost;\n",
    );
    if external_calls
        && kernels
            .iter()
            .any(|(_, _, k)| k.code.iter().any(|op| matches!(op, Instruction::Field(_))))
    {
        text.push_str(
            "\n#[inline(never)]\nfn linear(r: &[u64], [mut lo, mut hi]: [u64; 2], terms: &[(u32, [u64; 2])]) -> zoltraak_witness::E {\n    use zoltraak_witness::K;\n    for &(index, [a, b]) in terms {\n        let value = K(r[index as usize]);\n        lo ^= match a { 0 => 0, 1 => value.0, c => (value * K(c)).0 };\n        hi ^= match b { 0 => 0, 1 => value.0, c => (value * K(c)).0 };\n    }\n    zoltraak_witness::E::new(lo, hi)\n}\n",
        );
    }
    let mut symbols = BTreeSet::new();
    let mut dynamic = BTreeSet::new();
    let mut advice_functions = BTreeMap::new();
    const BLOCK_SIZE: usize = 256;
    for &(id, symbol, k) in kernels {
        if symbol.is_empty()
            || !symbol
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || c == b'_')
            || !symbols.insert(symbol)
        {
            return Err(Error::description_must_not_happen("invalid native witness symbol".into()));
        }
        let origin = k.origin;
        let source_file = std::path::Path::new(origin.file())
            .strip_prefix(env!("CARGO_MANIFEST_DIR"))
            .unwrap_or_else(|_| std::path::Path::new(origin.file()))
            .display();
        let source_line = origin.line();
        let attribute = if external_calls { "#[inline(never)]\n" } else { "" };
        let registers = if external_calls {
            format!("vec![0u64; {}]", k.registers)
        } else {
            format!("[0u64; {}]", k.registers)
        };
        writeln!(text, "\n// Component {id} defined at {source_file}:{source_line}.\n{attribute}pub fn witness_{symbol}<H: NativeHost>(h: &mut H, args: [u64; {}]) -> Result<[u64; {}], H::Error> {{", k.inputs, k.outputs.len()).unwrap();
        writeln!(
            text,
            "    let mut r = {registers};\n    r[..{}].copy_from_slice(&args);",
            k.inputs
        )
        .unwrap();
        // Bound Rust's compile-time work for very large straight-line kernels.
        // These ordinary function calls do not change the witness job boundary.
        let mut blocks = if external_calls && k.code.len() > BLOCK_SIZE {
            vec![String::new(); k.code.len().div_ceil(BLOCK_SIZE)]
        } else {
            Vec::new()
        };
        for (index, op) in k.code.iter().enumerate() {
            let body = if blocks.is_empty() {
                &mut text
            } else {
                &mut blocks[index / BLOCK_SIZE]
            };
            let stmt = match op {
                Instruction::Advice(site, ctx, dest) => format!(
                    "h.advice({id}, {site:?}, &[{}], &mut r[{:?}])?;",
                    list(ctx, |&w| word(w)),
                    dest
                ),
                Instruction::Call(target, args, dest) => {
                    let args_text = list(args, |&w| word(w));
                    let call = match target.0 {
                        Source::Constant(v) => {
                            let target = u32::try_from(v)
                                .map_err(|_| Error::must_not_happen(crate::ErrorPath::Witness, "DSL component ID"))?;
                            if let Some(symbol) = name(target) {
                                format!("witness_{symbol}(h, [{args_text}])?")
                            } else if natives.iter().any(|(native_id, _)| *native_id == target) {
                                format!("witness_native_{target}(h, {id}, [{args_text}])?")
                            } else {
                            writeln!(body, "    h.external({id}, {target}, &[{args_text}], &mut r[{dest:?}])?;").unwrap();
                                continue;
                            }
                        }
                        Source::Register(_) => {
                            dynamic.insert((args.len(), dest.len()));
                            format!(
                                "call_{}_{}(h, {id}, {}, [{args_text}])?",
                                args.len(),
                                dest.len(),
                                word(*target)
                            )
                        }
                    };
                    if dest.is_empty() {
                        format!("{call};")
                    } else {
                        format!(
                            "let result = {call};\n    r[{dest:?}].copy_from_slice(&result);"
                        )
                    }
                }
                _ => compute_statement(op, external_calls, &mut advice_functions)?,
            };
            writeln!(body, "    {stmt}").unwrap();
        }
        for block in 0..blocks.len() {
            writeln!(text, "    block_{id}_{block}(h, &mut r)?;").unwrap();
        }
        let outputs = list(&k.outputs, |&w| word(w));
        let (physical, cols) = (k.id, &k.columns);
        if external_calls {
            writeln!(text, "    let outputs = [{outputs}];").unwrap();
            if cols.iter().copied().eq(0..cols.len()) && !cols.is_empty() {
                writeln!(text, "    r.truncate({});\n    h.push_frame({physical}, r);", cols.len()).unwrap();
            } else if cols.is_empty() {
                writeln!(text, "    h.push_frame({physical}, vec![0]);").unwrap();
            } else {
                writeln!(text, "    const COLUMNS: &[usize] = &{cols:?};\n    h.push_frame({physical}, COLUMNS.iter().map(|&i| r[i]).collect());").unwrap();
            }
            writeln!(text, "    Ok(outputs)\n}}").unwrap();
        } else {
            let row = if cols.is_empty() {
                "0".to_owned()
            } else {
                list(cols, |i| format!("r[{i}]"))
            };
            writeln!(text, "    h.push_frame({physical}, vec![{row}]);").unwrap();
            writeln!(text, "    Ok([{outputs}])\n}}").unwrap();
        }
        for (block, body) in blocks.iter().enumerate() {
            let first = block * BLOCK_SIZE;
            let end = (first + BLOCK_SIZE).min(k.code.len());
            writeln!(text, "\n// Component {id} at {source_file}:{source_line}, lowered instructions {first}..{end}.\n#[inline(never)]\nfn block_{id}_{block}<H: NativeHost>(h: &mut H, r: &mut [u64]) -> Result<(), H::Error> {{\n    let _ = &h;\n{body}    Ok(())\n}}").unwrap();
        }
    }
    for (id, native) in natives {
        let (inputs, outputs) = native.signature();
        let witness = native.witness;
        let returns = &native.returns;
        let origin = native.origin;
        let file = std::path::Path::new(origin.file());
        let file = file.strip_prefix(env!("CARGO_MANIFEST_DIR")).unwrap_or(file);
        writeln!(text, "\n// Native component {id} defined at {}:{}, using {witness}.", file.display(), origin.line()).unwrap();
        writeln!(text, "pub fn witness_native_{id}<H: NativeHost>(h: &mut H, owner: u32, args: [u64; {inputs}]) -> Result<[u64; {outputs}], H::Error> {{\n    let frame = {witness}(args);\n    let outputs = frame[{returns:?}].try_into().expect(\"validated native return layout\");\n    h.push_native_frame(owner, {id}, frame.to_vec());\n    Ok(outputs)\n}}").unwrap();
    }
    for (inputs, outputs) in dynamic {
        writeln!(text, "\nfn call_{inputs}_{outputs}<H: NativeHost>(h: &mut H, owner: u32, id: u64, args: [u64; {inputs}]) -> Result<[u64; {outputs}], H::Error> {{\n    match id {{").unwrap();
        for &(id, symbol, k) in kernels {
            if !external_calls && k.callable && (k.inputs, k.outputs.len()) == (inputs, outputs) {
                writeln!(text, "        {id} => witness_{symbol}(h, args),").unwrap();
            }
        }
        for (id, native) in natives {
            if native.signature() == (inputs, outputs) {
                writeln!(text, "        {id} => witness_native_{id}(h, owner, args),").unwrap();
            }
        }
        writeln!(text, "        _ => {{\n            let id = u32::try_from(id).map_err(|_| zoltraak_witness::NativeError::InvalidTarget)?;\n            let mut out = [0; {outputs}];\n            h.external(owner, id, &args, &mut out)?;\n            Ok(out)\n        }}\n    }}\n}}").unwrap();
    }
    if !advice_functions.is_empty() {
        writeln!(text, "\nmod static_advice {{").unwrap();
        for source in advice_functions.values() {
            writeln!(text, "    pub(super) {source}").unwrap();
        }
        writeln!(text, "}}").unwrap();
    }
    if external_calls {
        writeln!(text, "\npub fn run<H: NativeHost>(id: u32, h: &mut H, args: &[u64]) -> Result<Vec<u64>, H::Error> {{\n    match id {{").unwrap();
        for &(id, symbol, _) in kernels {
            writeln!(text, "        {id} => Ok(witness_{symbol}(h, args.try_into().map_err(|_| zoltraak_witness::NativeError::InvalidArguments)?)?.to_vec()),").unwrap();
        }
        writeln!(text, "        _ => Err(zoltraak_witness::NativeError::InvalidTarget.into()),\n    }}\n}}").unwrap();
    }
    Ok(text)
}

impl Kernel {
    /// Emit a standalone compiled instance that retains its registers between
    /// output groups. Place each emitted instance type in its own Rust module.
    pub fn rust_cached_witness(&self) -> Result<String> {
        use super::{InputKind, WitnessImage};

        let graph = self.witness_graph();
        let requests: Vec<_> = self.code.iter().filter_map(|op| match op {
            Instruction::Call(_, _, dest) | Instruction::Advice(_, _, dest) => Some((op, dest)),
            _ => None,
        }).collect();
        let destinations: Vec<_> = graph.inputs.iter().map(|input| match input.kind {
            InputKind::Arguments => 0..self.inputs,
            InputKind::Reply { step } => requests[step].1.clone(),
        }).collect();

        let mut text = String::from(
            "// @generated compiled witness groups.\nuse zoltraak_witness_runtime as zoltraak_witness;\nuse zoltraak_witness::{NativeError, cached::{Event, RegisterCache}};\n\npub struct Component(RegisterCache);\n\nimpl Component {\n",
        );
        let count = self.inputs;
        writeln!(text, "    pub fn new({}: [u64; {count}]) -> Self {{", if count == 0 { "_args" } else { "args" }).unwrap();
        writeln!(text, "        let cache = RegisterCache::new({}, &{destinations:?}, &[", self.registers).unwrap();
        // When one reply unlocks both a producer and a consumer, the FIFO
        // queues the producer first. Compute groups are sorted by preimage
        // size, and all output groups are registered after the computations.
        for preimage in graph.compute_groups.iter().map(|g| &g.preimage)
            .chain(graph.output_groups.iter().map(|g| &g.preimage))
        {
            writeln!(text, "            &[{}],", list(preimage, |input| input.0.to_string())).unwrap();
        }
        writeln!(text, "        ]);").unwrap();
        if count != 0 {
            writeln!(text, "        let mut cache = cache;\n        cache.request(0);\n        cache.supply(0, &args).expect(\"fixed-size arguments\");").unwrap();
        }
        text.push_str(
            "        Self(cache)\n    }\n\n    pub fn supply(&mut self, reply: usize, words: &[u64]) -> Result<(), NativeError> {\n        self.0.supply(reply, words)\n    }\n\n    pub fn advance(&mut self) -> Result<Vec<Event>, NativeError> {\n        let mut events = Vec::new();\n        while let Some(group) = self.0.pop_ready() {\n            match group {\n",
        );
        let mut advice_functions = BTreeMap::new();
        for (group, compute) in graph.compute_groups.iter().enumerate() {
            writeln!(text, "                {group} => {{\n                    let r = self.0.registers();").unwrap();
            for &index in &compute.instructions {
                let statement = compute_statement(&self.code[index], false, &mut advice_functions)?;
                writeln!(text, "                    {}", statement.replace("\n    ", "\n                    ")).unwrap();
            }
            writeln!(text, "                }}").unwrap();
        }
        for (index, output) in graph.output_groups.iter().enumerate() {
            let group = graph.compute_groups.len() + index;
            writeln!(text, "                {group} => {{").unwrap();
            for image in &output.images {
                match *image {
                    WitnessImage::Request(step) => {
                        let (op, destination) = requests[step];
                        let reply_words = destination.len();
                        let (reply, arguments, event) = match (op, graph.steps[step].output) {
                            (Instruction::Call(target, args, _), super::WitnessOutput::Call { reply, .. }) => (
                                reply,
                                args,
                                format!("Call {{ target: u32::try_from({}).map_err(|_| NativeError::InvalidTarget)?, arguments: args, reply: {}, reply_words: {reply_words} }}", word(*target), reply.0),
                            ),
                            (Instruction::Advice(site, context, _), super::WitnessOutput::Advice { reply, .. }) => (
                                reply,
                                context,
                                format!("Advice {{ site: {site:?}, context: args, reply: {}, reply_words: {reply_words} }}", reply.0),
                            ),
                            _ => unreachable!("request metadata"),
                        };
                        writeln!(text, "                    {{").unwrap();
                        if arguments.iter().any(|word| matches!(word.0, Source::Register(_)))
                            || matches!(op, Instruction::Call(Word(Source::Register(_)), ..))
                        {
                            writeln!(text, "                        let r = self.0.registers();").unwrap();
                        }
                        writeln!(text, "                        let args = vec![{}];\n                        let event = Event::{event};\n                        self.0.request({});\n                        events.push(event);\n                    }}", list(arguments, |&w| word(w)), reply.0).unwrap();
                    }
                    WitnessImage::ReturnedWord(index) => {
                        let value = match self.outputs[index].0 {
                            Source::Constant(value) => format!("{value}u64"),
                            Source::Register(slot) => format!("self.0.registers()[{slot}]"),
                        };
                        writeln!(text, "                    let value = {value};\n                    events.push(Event::ReturnedWord {{ index: {index}, value }});").unwrap();
                    }
                    WitnessImage::Frame => {
                        let words = if self.columns.is_empty() {
                            "vec![0]".to_owned()
                        } else {
                            writeln!(text, "                    let r = self.0.registers();").unwrap();
                            format!("{:?}.into_iter().map(|i| r[i]).collect()", self.columns)
                        };
                        writeln!(text, "                    events.push(Event::CommittedFrame {{ component: {}, words: {words} }});", self.id).unwrap();
                    }
                    WitnessImage::CommittedWord(_) => unreachable!("complete frame output"),
                }
            }
            writeln!(text, "                }}").unwrap();
        }
        text.push_str("                _ => unreachable!(\"compiled group ID\"),\n            }\n        }\n        Ok(events)\n    }\n}\n");
        if !advice_functions.is_empty() {
            writeln!(text, "\nmod static_advice {{").unwrap();
            for source in advice_functions.values() {
                writeln!(text, "    pub(super) {source}").unwrap();
            }
            writeln!(text, "}}").unwrap();
        }
        Ok(text)
    }
}
