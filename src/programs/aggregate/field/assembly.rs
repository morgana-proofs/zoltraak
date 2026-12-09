//! Link the fixed recursive call graph before compiling its staged witness kernels.
use crate::{literal_id, programs::xmss_dsl::circuit::{self as components, REGISTRY}};
use crate::{Component, Program, Result, dsl};
#[cfg(feature = "prover")]
use crate::{Error, description::Tuple};
use std::sync::{Arc, OnceLock};

pub(in crate::programs::aggregate) struct Definition {
    pub inputs: usize,
    pub body: dsl::Definition,
    callable: Option<usize>,
    outputs: usize,
}
impl Definition {
    pub(in crate::programs::aggregate) fn word(
        callable: Option<usize>,
        inputs: usize,
        outputs: usize,
        body: dsl::Definition,
    ) -> Self {
        Self {
            callable,
            inputs,
            outputs,
            body,
        }
    }
}
pub(in crate::programs::aggregate) type Linked = Arc<OnceLock<Plan>>;
pub(in crate::programs::aggregate) struct Plan {
    pub(super) kernel: dsl::Kernel,
    #[cfg(feature = "prover")]
    sends: Vec<Tuple>,
    #[cfg(feature = "prover")]
    pub runner: OnceLock<RecursiveKernel>,
}
#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(in crate::programs::aggregate) struct Kernel(Linked);
enum Item {
    Raw(Component),
    Word(dsl::Definition, Linked),
}
pub(in crate::programs::aggregate) struct Assembly {
    components: Vec<Item>,
    signatures: Vec<Option<(usize, usize)>>,
    entry: u32,
    version: u32,
}
impl Assembly {
    pub fn new(p: Program) -> Self {
        let mut signatures = vec![None; p.components.len()];
        signatures[super::super::partition::PERM] = Some((25, 25));
        signatures[literal_id!(REGISTRY; components::verify)] = Some((1, 0));
        Self {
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
        if let Some(target) = d.callable {
            assert_eq!(id, target);
        }
        let k = Arc::new(OnceLock::new());
        self.signatures.push(d.callable.map(|_| (d.inputs, d.outputs)));
        self.components.push(Item::Word(d.body, k.clone()));
        Kernel(k)
    }
    pub fn finish(self) -> Result<(Program, Vec<Linked>)> {
        let mut main = Vec::with_capacity(self.components.len());
        let mut kernels = Vec::new();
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
                            kernel: compiled.kernel,
                            #[cfg(feature = "prover")]
                            sends,
                            #[cfg(feature = "prover")]
                            runner: OnceLock::new(),
                        })
                        .is_ok(),
                        "recursive kernel linked twice"
                    );
                    kernels.push(k);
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
        Ok((p, kernels))
    }
}

pub(in crate::programs::aggregate) fn linked_kernel(link: &Linked) -> &dsl::Kernel {
    &link.get().expect("linked recursive kernel").kernel
}

#[cfg(feature = "prover")]
pub(in crate::programs::aggregate) enum Request<'a> {
    Call(usize, &'a [u64]),
    Event { current: u64, observe: bool, bits: u32 },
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
        let sends = &self.0.get().expect("linked recursive kernel").sends;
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
            Request::Call(id, args) => call(id, args),
            _ => Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "recursive transcript not attached")),
        })
    }
    pub fn run_io(
        &self,
        args: &[u64],
        advice: &[u64],
        solve: impl FnMut(Request) -> Result<Vec<u64>>,
    ) -> Result<(Frame, Vec<u64>)> {
        let plan = self.0.get().expect("linked recursive kernel");
        let run = plan.runner.get().ok_or(Error::must_not_happen(crate::ErrorPath::Aggregation, "recursive witness kernels are not attached"))?;
        let (frame, values) = run_compiled(*run, &plan.kernel, args, advice, solve)?;
        Ok((Frame(frame), values))
    }
}

#[cfg(feature = "prover")]
pub(in crate::programs::aggregate) fn run_compiled(
    run: RecursiveKernel,
    kernel: &dsl::Kernel,
    args: &[u64],
    advice: &[u64],
    mut solve: impl FnMut(Request) -> Result<Vec<u64>>,
) -> Result<(Vec<u64>, Vec<u64>)> {
    let id = kernel.component_id();
    let mut host = RecursiveHost {
        advice,
        solve: RequestHandler::new(&mut solve),
        frame: None,
    };
    let outputs = run(id, &mut host, args)?;
    if !host.advice.is_empty() {
        return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "unconsumed recursive component advice"));
    }
    let frame = host.frame.ok_or(Error::must_not_happen(crate::ErrorPath::Aggregation, "missing recursive witness frame"))?;
    Ok((frame, outputs))
}

#[cfg(feature = "prover")]
pub struct RecursiveHost<'a> {
    advice: &'a [u64],
    solve: RequestHandler<'a>,
    frame: Option<Vec<u64>>,
}

#[cfg(feature = "prover")]
pub type RecursiveKernel = fn(u32, &mut RecursiveHost<'_>, &[u64]) -> Result<Vec<u64>>;

/// A scoped callback ABI for the existing host coordinators. Its concrete
/// type lets all callers share one copy of each generated kernel.
#[cfg(feature = "prover")]
struct RequestHandler<'a> {
    context: std::ptr::NonNull<()>,
    call: unsafe fn(std::ptr::NonNull<()>, Request<'_>) -> Result<Vec<u64>>,
    borrow: std::marker::PhantomData<&'a mut ()>,
}

#[cfg(feature = "prover")]
impl<'a> RequestHandler<'a> {
    fn new<F: FnMut(Request<'_>) -> Result<Vec<u64>>>(solve: &'a mut F) -> Self {
        unsafe fn invoke<F: FnMut(Request<'_>) -> Result<Vec<u64>>>(
            context: std::ptr::NonNull<()>,
            request: Request<'_>,
        ) -> Result<Vec<u64>> {
            // The constructor stores a pointer to F and holds its exclusive borrow.
            unsafe { context.cast::<F>().as_mut()(request) }
        }

        Self {
            context: std::ptr::NonNull::from(solve).cast(),
            call: invoke::<F>,
            borrow: std::marker::PhantomData,
        }
    }

    fn solve(&mut self, request: Request<'_>) -> Result<Vec<u64>> {
        // Only the matching constructor can pair a context and callback. The
        // borrow prevents use after free, and &mut self serializes invocations.
        unsafe { (self.call)(self.context, request) }
    }
}

#[cfg(feature = "prover")]
impl zoltraak_witness_runtime::NativeHost for RecursiveHost<'_> {
    type Error = Error;

    fn advice(&mut self, _: u32, site: &'static str, context: &[u64], out: &mut [u64]) -> Result<()> {
        match (site, context) {
            ("words", _) => {
                let (values, remaining) = self.advice.split_at_checked(out.len())
                    .ok_or(Error::must_not_happen(crate::ErrorPath::Aggregation, "recursive component advice exhausted"))?;
                self.advice = remaining;
                out.copy_from_slice(values);
                Ok(())
            }
            ("transcript", &[current, 0, _, _]) => copy_reply(out, &[current, 0, 0]),
            ("transcript", &[current, _, observe, bits]) => {
                let values = self.solve.solve(Request::Event {
                    current,
                    observe: observe != 0,
                    bits: bits as u32,
                })?;
                copy_reply(out, &values)
            }
            _ => Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "unexpected recursive witness request")),
        }
    }

    fn external(&mut self, _: u32, target: u32, args: &[u64], out: &mut [u64]) -> Result<()> {
        let values = self.solve.solve(Request::Call(target as usize, args))?;
        copy_reply(out, &values)
    }

    fn push_frame(&mut self, _: u32, frame: Vec<u64>) {
        self.frame = Some(frame);
    }
}

#[cfg(feature = "prover")]
fn copy_reply(out: &mut [u64], values: &[u64]) -> Result<()> {
    if out.len() != values.len() {
        return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "DSL witness response length"));
    }
    out.copy_from_slice(values);
    Ok(())
}
