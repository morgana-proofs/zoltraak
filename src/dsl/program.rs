use super::{
    Bit, Builder, Continuation, Definition, Instruction, Kernel, Request, Source, Stage, Word,
};
use crate::{Error, Result};
use super::native::NativeDefinition;

pub struct Program {
    pub source: crate::Program,
    kernels: Vec<Option<Kernel>>,
    pub(super) natives: Vec<(u32, NativeDefinition)>,
}

pub struct Execution {
    pub outputs: Vec<u64>,
    /// Indexed by physical component, then by visit. Accepted directly by `pack_frames`.
    pub frames: Vec<Vec<Vec<u64>>>,
}

/// A component whose witness is supplied by the host, using the ordinary call ABI.
pub struct External {
    pub component: crate::Component,
    pub inputs: usize,
    pub outputs: usize,
}

pub(super) enum LinkComponent {
    Dsl(Definition),
    Native(NativeDefinition),
    External(External),
}

impl Program {
    /// Logical component IDs are positions in `definitions`.
    pub fn compile(entry: u32, definitions: Vec<Definition>) -> Result<Self> {
        Self::compile_with_externals(entry, definitions, vec![])
    }
    /// External IDs follow the definitions.
    pub fn compile_with_externals(
        entry: u32,
        definitions: Vec<Definition>,
        externals: Vec<External>,
    ) -> Result<Self> {
        Self::link(
            entry,
            definitions.into_iter().map(LinkComponent::Dsl)
                .chain(externals.into_iter().map(LinkComponent::External))
                .collect(),
        )
    }

    pub(super) fn link(entry: u32, entries: Vec<LinkComponent>) -> Result<Self> {
        if !matches!(entries.get(entry as usize), Some(LinkComponent::Dsl(_) | LinkComponent::Native(_))) {
            return Err(Error::description_must_not_happen("unknown DSL entry component".into()));
        }
        let signatures: Vec<_> = entries
            .iter()
            .map(|entry| match entry {
                LinkComponent::Dsl(d) => d.callable.then_some((d.body.inputs, d.outputs.len())),
                LinkComponent::Native(n) => Some(n.signature()),
                LinkComponent::External(e) => Some((e.inputs, e.outputs)),
            })
            .collect();
        let mut components = Vec::with_capacity(entries.len());
        let mut kernels = Vec::with_capacity(entries.len());
        let mut natives = Vec::new();
        for (id, entry) in entries.into_iter().enumerate() {
            match entry {
                LinkComponent::Dsl(def) => {
                    let compiled = def.compile(id as u32, &signatures)?;
                    components.push(compiled.component);
                    kernels.push(Some(compiled.kernel));
                }
                LinkComponent::Native(native) => {
                    components.push(native.component(id as u32)?);
                    natives.push((id as u32, native));
                    kernels.push(None);
                }
                LinkComponent::External(external) => {
                    components.push(external.component);
                    kernels.push(None);
                }
            }
        }
        let source = crate::Program {
            version: crate::PROTOCOL_VERSION,
            entry,
            components,
        };
        source.validate()?;
        Ok(Self { source, kernels, natives })
    }
    pub fn kernel(&self, id: u32) -> Result<&Kernel> {
        self.kernels
            .get(id as usize)
            .and_then(Option::as_ref)
            .ok_or(Error::must_not_happen(crate::ErrorPath::Witness, "unknown DSL component"))
    }

    pub(crate) fn run_native(&self, id: u32, arguments: &[u64]) -> Result<Option<super::Finished>> {
        let Some((_, native)) = self.natives.iter().find(|(target, _)| *target == id) else {
            return Ok(None);
        };
        let frame = (native.run)(arguments)?;
        let outputs = frame[native.returns.clone()].to_vec();
        Ok(Some(super::Finished { outputs, frames: [(id, frame)] }))
    }
    /// Drive a call tree with an explicit stack. Advice gets the component ID, site, context and arity.
    pub fn run(
        &self,
        id: u32,
        arguments: &[u64],
        mut advice: impl FnMut(u32, &'static str, &[u64], usize) -> Result<Vec<u64>>,
    ) -> Result<Execution> {
        self.run_with(id, arguments, |current, request, needed, _| match request {
            Request::Advice { site, context } => advice(current, site, context, needed).map(Some),
            Request::Call { .. } => Ok(None),
        })
    }
    /// A host may resolve a native call and record its frame, or enqueue an independent call.
    /// Returning None on an ordinary call dispatches the callee's generated witness program.
    pub fn run_with(
        &self,
        id: u32,
        arguments: &[u64],
        mut host: impl FnMut(u32, &Request, usize, &mut [Vec<Vec<u64>>]) -> Result<Option<Vec<u64>>>,
    ) -> Result<Execution> {
        let mut frames = vec![vec![]; self.source.components.len()];
        let mut stack: Vec<(u32, Continuation<'_>)> = Vec::new();
        let mut current = id;
        let mut stage = match self.run_native(id, arguments)? {
            Some(done) => Stage::Finished(done),
            None => self.kernel(id)?.start(arguments)?,
        };
        loop {
            stage = match stage {
                Stage::Waiting(request, next) => {
                    match host(current, &request, next.expected_words(), &mut frames)? {
                        Some(answer) => next.resume(&answer)?,
                        None => {
                            let Request::Call { target, arguments } = request else {
                                return Err(Error::must_not_happen(crate::ErrorPath::Witness, "missing DSL witness advice"));
                            };
                            if let Some(done) = self.run_native(target, &arguments)? {
                                for (id, frame) in done.frames {
                                    frames[id as usize].push(frame);
                                }
                                stage = next.resume(&done.outputs)?;
                                continue;
                            }
                            let callee = self.kernel(target)?;
                            if !callee.callable || callee.outputs.len() != next.expected_words() {
                                return Err(Error::must_not_happen(crate::ErrorPath::Witness, "DSL callee signature"));
                            }
                            stack.push((current, next));
                            current = target;
                            callee.start(&arguments)?
                        }
                    }
                }
                Stage::Finished(done) => {
                    for (id, frame) in done.frames {
                        frames[id as usize].push(frame);
                    }
                    let Some((parent, next)) = stack.pop() else {
                        return Ok(Execution {
                            outputs: done.outputs,
                            frames,
                        });
                    };
                    current = parent;
                    next.resume(&done.outputs)?
                }
            };
        }
    }
}

impl Builder {
    // The ordinary RCS call tuple contains a flat payload, so the linker also binds
    // the input/output split when a program computes a callee ID at runtime.
    pub(super) fn link_calls(&mut self, signatures: &[Option<(usize, usize)>]) -> Result<()> {
        let mut dynamic = Vec::new();
        for op in &self.code {
            let Instruction::Call(target, args, dest) = op else {
                continue;
            };
            let signature = (args.len(), dest.len());
            match target.0 {
                Source::Constant(id) => {
                    if usize::try_from(id)
                        .ok()
                        .and_then(|i| signatures.get(i))
                        .copied()
                        .flatten()
                        != Some(signature)
                    {
                        return Err(Error::description_must_not_happen(
                            "unknown DSL callee or call signature".into(),
                        ));
                    }
                }
                Source::Register(_) if !dynamic.contains(&(*target, signature)) => {
                    dynamic.push((*target, signature))
                }
                _ => {}
            }
        }
        for (target, signature) in dynamic {
            let mut allowed: Vec<_> = signatures.iter().map(|s| *s == Some(signature)).collect();
            let last = allowed
                .iter()
                .rposition(|&v| v)
                .ok_or_else(|| Error::description_must_not_happen("no DSL callee with this signature".into()))?;
            let size = (last + 1).next_power_of_two();
            allowed.resize(size, false);
            let bits = size.ilog2() as u8;
            self.assert_unsigned(target, bits);
            if allowed.iter().all(|&b| b) {
                continue;
            }
            let inverted = self.xor(target, Word::constant(u64::MAX));
            self.allow_targets([inverted, target], bits, &allowed, Word::constant(1).bit(0));
        }
        Ok(())
    }
    fn allow_targets(&mut self, target: [Word; 2], bits: u8, allowed: &[bool], prefix: Bit) {
        if allowed.iter().all(|&b| b) {
            return;
        }
        let mid = allowed.len() / 2;
        for (word, half) in target.into_iter().zip([&allowed[..mid], &allowed[mid..]]) {
            if half.iter().all(|&b| b) {
                continue;
            }
            let bit = word.bit(bits - 1);
            if half.iter().any(|&b| b) {
                let child = self.and_bits(prefix, bit);
                self.allow_targets(target, bits - 1, half, child);
            } else {
                self.assert_bit_product(prefix, bit, Word::constant(0).bit(0));
            }
        }
    }
}
