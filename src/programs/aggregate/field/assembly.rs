//! Link the fixed recursive call graph before compiling its staged witness kernels.
use super::reference;
use crate::{Component, Program, Result, dsl};
#[cfg(feature = "prover")]
use crate::{Error, description::Tuple};
use std::sync::{Arc, OnceLock};

#[derive(Copy, Clone, PartialEq, Eq)]
pub(in crate::programs::aggregate) enum Backend {
    Reference,
    Dsl,
}

pub(in crate::programs::aggregate) enum Definition {
    Reference(Component, reference::Kernel),
    Word {
        callable: Option<usize>,
        inputs: usize,
        outputs: usize,
        body: dsl::Definition,
    },
}
impl Definition {
    pub(in crate::programs::aggregate) fn word(
        callable: Option<usize>,
        inputs: usize,
        outputs: usize,
        body: dsl::Definition,
    ) -> Self {
        Self::Word {
            callable,
            inputs,
            outputs,
            body,
        }
    }
}
type Linked = Arc<OnceLock<Plan>>;
pub(in crate::programs::aggregate) struct Plan {
    #[cfg(feature = "prover")]
    kernel: dsl::Kernel,
    #[cfg(feature = "prover")]
    sends: Vec<Tuple>,
}
#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(in crate::programs::aggregate) enum Kernel {
    Reference(reference::Kernel),
    Word(Linked),
}
enum Item {
    Raw(Component),
    Word(dsl::Definition, Linked),
}
pub(in crate::programs::aggregate) struct Assembly {
    pub mode: Backend,
    components: Vec<Item>,
    signatures: Vec<Option<(usize, usize)>>,
    entry: u32,
    version: u32,
}
impl Assembly {
    pub fn new(p: Program, mode: Backend) -> Self {
        let mut signatures = vec![None; p.components.len()];
        signatures[super::super::partition::PERM] = Some((25, 25));
        signatures[crate::programs::xmss::VERIFY_SIGNATURE] = Some((1, 0));
        Self {
            mode,
            components: p.components.into_iter().map(Item::Raw).collect(),
            signatures,
            entry: p.entry,
            version: p.version,
        }
    }
    pub fn len(&self) -> usize {
        self.components.len()
    }
    pub fn raw(&mut self, c: Component, sig: Option<(usize, usize)>) {
        self.components.push(Item::Raw(c));
        self.signatures.push(sig);
    }
    pub fn add(&mut self, d: Definition) -> Kernel {
        let id = self.len();
        match d {
            Definition::Reference(c, k) => {
                self.raw(c, None);
                Kernel::Reference(k)
            }
            Definition::Word {
                callable,
                inputs,
                outputs,
                body,
            } => {
                if let Some(target) = callable {
                    assert_eq!(id, target);
                }
                let k = Arc::new(OnceLock::new());
                self.signatures.push(callable.map(|_| (inputs, outputs)));
                self.components.push(Item::Word(body, k.clone()));
                Kernel::Word(k)
            }
        }
    }
    pub fn finish(self) -> Result<Program> {
        let mut main = Vec::with_capacity(self.components.len());
        for (id, item) in self.components.into_iter().enumerate() {
            match item {
                Item::Raw(c) => main.push(c),
                Item::Word(d, k) => {
                    let compiled = d.compile(id as u32, &self.signatures)?;
                    #[cfg(feature = "prover")]
                    let sends = compiled
                        .component
                        .left
                        .iter()
                        .filter(|t| {
                            !matches!(
                                t.first(),
                                Some(crate::description::WordSource::Constant(0..=2)) | None
                            )
                        })
                        .cloned()
                        .collect();
                    assert!(
                        k.set(Plan {
                            #[cfg(feature = "prover")]
                            kernel: compiled.kernel,
                            #[cfg(feature = "prover")]
                            sends,
                        })
                        .is_ok(),
                        "recursive kernel linked twice"
                    );
                    main.push(compiled.component);
                }
            }
        }
        let p = Program {
            version: self.version,
            entry: self.entry,
            components: main,
        };
        p.validate()?;
        Ok(p)
    }
}

#[cfg(feature = "prover")]
pub(in crate::programs::aggregate) struct Frame(Vec<u64>);
#[cfg(feature = "prover")]
impl Frame {
    pub fn emit(self, id: usize, out: &mut [Vec<Vec<u64>>]) {
        out[id].push(self.0);
    }
}
#[cfg(feature = "prover")]
impl Kernel {
    pub fn messages<'a>(
        &'a self,
        frame: &'a Frame,
    ) -> impl Iterator<Item = (&'a Tuple, &'a [u64])> {
        let sends = match self {
            Self::Reference(k) => k.ports(),
            Self::Word(k) => &k.get().expect("linked recursive kernel").sends,
        };
        sends.iter().map(|t| (t, frame.0.as_slice()))
    }
    pub fn sent(&self, tag: u64, frame: &Frame) -> Option<Vec<u64>> {
        self.messages(frame)
            .find(|(t, f)| t[0].evaluate(f) == tag)
            .map(|(t, f)| t[1..].iter().map(|v| v.evaluate(f)).collect())
    }
    pub fn receipts(&self, tag: u64, frame: &Frame) -> Vec<Vec<u64>> {
        self.messages(frame)
            .filter(|(t, _)| t[0] == crate::description::WordSource::Constant(tag))
            .map(|(t, f)| t[1..].iter().map(|v| v.evaluate(f)).collect())
            .collect()
    }
    pub fn run(
        &self,
        args: &[u64],
        advice: &[u64],
        mut call: impl FnMut(usize, &[u64]) -> Result<Vec<u64>>,
    ) -> Result<(Frame, Vec<u64>)> {
        self.run_io(args, advice, |r| match r {
            reference::Request::Call(id, args) => call(id, args),
            _ => Err(Error::Statement("recursive transcript not attached")),
        })
    }
    pub fn run_io(
        &self,
        args: &[u64],
        mut advice: &[u64],
        mut solve: impl FnMut(reference::Request) -> Result<Vec<u64>>,
    ) -> Result<(Frame, Vec<u64>)> {
        let plan = match self {
            Self::Reference(k) => {
                let (frame, v) = k.run_io(args, advice, solve)?;
                return Ok((Frame(frame), v));
            }
            Self::Word(k) => k.get().expect("linked recursive kernel"),
        };
        let mut stage = plan.kernel.start(args)?;
        loop {
            stage = match stage {
                dsl::Stage::Finished(done) => {
                    if !advice.is_empty() {
                        return Err(Error::Statement("unconsumed recursive component advice"));
                    }
                    let [(_, row)] = done.frames;
                    return Ok((Frame(row), done.outputs));
                }
                dsl::Stage::Waiting(req, next) => match req {
                    dsl::Request::Call { target, arguments } => next.resume(&solve(
                        reference::Request::Call(target as usize, &arguments),
                    )?)?,
                    dsl::Request::Advice { site: "words", .. } => {
                        let (v, rest) = advice
                            .split_at_checked(next.expected_words())
                            .ok_or(Error::Statement("recursive component advice exhausted"))?;
                        advice = rest;
                        next.resume(v)?
                    }
                    dsl::Request::Advice {
                        site: "transcript",
                        context,
                    } => {
                        let &[current, enabled, observe, bits] = context.as_slice() else {
                            return Err(Error::Statement("recursive transcript context"));
                        };
                        if enabled == 0 {
                            next.resume(&[current, 0, 0])?
                        } else {
                            next.resume(&solve(reference::Request::Event {
                                current,
                                observe: observe != 0,
                                bits: bits as u32,
                            })?)?
                        }
                    }
                    _ => return Err(Error::Statement("unexpected recursive witness request")),
                },
            };
        }
    }
}
