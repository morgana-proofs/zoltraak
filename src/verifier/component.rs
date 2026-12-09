//! Review API for verifier components. Define each straight-line body once in
//! [`ComponentProgram::body`]. [`run`] evaluates it with LeanVM's transcript. [`extract`]
//! visits each reachable body once, with symbolic inputs and no proof or header.

use crate::{Digest, E, Error, Result, error::require, transcript::ProofTranscript};
use leanvm_verifier::Read;
use serde::Serialize;
use std::{
    collections::{HashMap, HashSet},
    hash::Hash,
    marker::PhantomData,
};

/// Positional inputs or results, grouped by type. Calls move both kinds of handle.
#[derive(Debug, Serialize)]
pub struct Frame<F, N, H, T> {
    pub fields: Vec<F>,
    pub indices: Vec<N>,
    pub buffers: Vec<H>,
    pub transcripts: Vec<T>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct Layout {
    pub fields: usize,
    pub indices: usize,
    pub buffers: usize,
    pub transcripts: usize,
}

impl<F, N, H, T> Frame<F, N, H, T> {
    fn layout(&self) -> Layout {
        Layout {
            fields: self.fields.len(),
            indices: self.indices.len(),
            buffers: self.buffers.len(),
            transcripts: self.transcripts.len(),
        }
    }
}

pub type Args<B> = Frame<
    <B as Backend>::Field,
    <B as Backend>::Index,
    <B as Backend>::Buffer,
    <B as Backend>::Transcript,
>;

/// The program may hold a prepared verifier key. Its labels identify component definitions.
/// Public sizes and predicates are backend values supplied at run time.
/// Each body takes ownership of its inputs and returns its results.
pub trait ComponentProgram {
    type Label: Copy + Eq + Hash;
    /// Precomputed Fiat–Shamir domain of this fixed program.
    fn program_id(&self) -> Digest;
    fn entry(&self) -> Self::Label;
    fn signature(&self, label: Self::Label) -> (Layout, Layout);
    fn body<B: Backend<Label = Self::Label>>(
        &self,
        label: Self::Label,
        b: &mut B,
        args: Args<B>,
    ) -> Result<Args<B>>;
}

/// Buffer and transcript operations take an exclusive borrow of the selected handle.
/// A component can keep one handle while transferring another in a call.
pub trait Backend: Sized {
    type Label;
    /// A callable name. Lift a fixed program label with `.into()`.
    type Name: Copy + From<Self::Label>;
    type Field: Copy;
    type Index: Copy;
    type Predicate;
    type Buffer;
    type Transcript;

    fn literal(&mut self, value: E) -> Self::Field;
    fn add(&mut self, a: Self::Field, b: Self::Field) -> Self::Field;
    fn mul(&mut self, a: Self::Field, b: Self::Field) -> Self::Field;
    fn index(&mut self, n: usize) -> Self::Index;
    fn index_add(&mut self, a: Self::Index, b: Self::Index) -> Result<Self::Index>;
    fn index_sub(&mut self, a: Self::Index, b: Self::Index) -> Result<Self::Index>;
    fn less(&mut self, a: Self::Index, b: Self::Index) -> Self::Predicate;
    /// Choose a callable name. Every possible target at one call site shares a signature.
    fn select_name(
        &mut self,
        condition: Self::Predicate,
        yes: Self::Name,
        no: Self::Name,
    ) -> Self::Name;
    fn check_equal(&mut self, a: Self::Field, b: Self::Field) -> Result<()>;
    /// Open a fresh cursor over the indexed proof bytes. The Fiat–Shamir seed
    /// binds the fixed program ID and the low and high 128-bit halves of the digest.
    fn spawn_transcript(
        &mut self,
        proof: Self::Index,
        digest: [Self::Field; 2],
    ) -> Result<Self::Transcript>;
    fn read_scalar(&mut self, t: &mut Self::Transcript) -> Result<Self::Field>;
    fn sample(&mut self, t: &mut Self::Transcript) -> Self::Field;
    fn grind(&mut self, t: &mut Self::Transcript, bits: Self::Index) -> Result<()>;
    /// Pinned LeanVM sumcheckRoundPoly. The coefficient count is fixed in the body.
    fn round_poly<const N: usize>(
        &mut self,
        t: &mut Self::Transcript,
        claim: Self::Field,
        equality: Option<Self::Field>,
    ) -> Result<[Self::Field; N]>;
    /// Consume the handle and require its front and back proof cursors to meet.
    fn finish_transcript(&mut self, t: Self::Transcript) -> Result<()>;
    fn alloc(&mut self, length: Self::Index) -> Result<Self::Buffer>;
    fn store(&mut self, h: &mut Self::Buffer, i: Self::Index, value: Self::Field) -> Result<()>;
    fn load(&mut self, h: &mut Self::Buffer, i: Self::Index) -> Result<Self::Field>;
    fn call(&mut self, callee: Self::Name, args: Args<Self>) -> Result<Args<Self>>;
}

#[derive(Debug)]
pub struct Buffer(Vec<Option<E>>);

impl Buffer {
    pub fn alloc(length: usize) -> Result<Self> {
        let mut cells = Vec::new();
        cells
            .try_reserve_exact(length)
            .map_err(|_| Error::Reduction("component buffer capacity"))?;
        cells.resize(length, None);
        Ok(Self(cells))
    }
    pub fn store(&mut self, i: usize, value: E) -> Result<()> {
        *self
            .0
            .get_mut(i)
            .ok_or(Error::Reduction("component store index"))? = Some(value);
        Ok(())
    }
    pub fn load(&mut self, i: usize) -> Result<E> {
        self.0.get(i).copied().flatten().ok_or(Error::Reduction(
            "component load index or uninitialized cell",
        ))
    }
}

/// Move-only ownership of a single session in the native runner.
#[derive(Debug)]
pub struct TranscriptHandle(usize);

enum Session<'a> {
    Open(Box<ProofTranscript<'a>>),
    Finished(Read),
}

pub struct Native<'a, P> {
    program: &'a P,
    program_id: Digest,
    proofs: Vec<(&'a [u8], bool)>,
    sessions: Vec<Session<'a>>,
    rejected: bool,
}

impl<'a, P> Native<'a, P> {
    fn transcript(&mut self, handle: &mut TranscriptHandle) -> &mut ProofTranscript<'a> {
        match &mut self.sessions[handle.0] {
            Session::Open(t) => t,
            Session::Finished(_) => unreachable!("finish consumes the only handle"),
        }
    }
    /// A failed instruction rejects the run even if a body drops its Result.
    fn checked<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        require(!self.rejected, "component already rejected")?;
        let v = f(self).inspect_err(|_| self.rejected = true)?;
        require(!self.rejected, "component already rejected")?;
        Ok(v)
    }
}

impl<P: ComponentProgram> Backend for Native<'_, P> {
    type Label = P::Label;
    type Name = P::Label;
    type Field = E;
    type Index = usize;
    type Predicate = bool;
    type Buffer = Buffer;
    type Transcript = TranscriptHandle;

    fn literal(&mut self, value: E) -> E {
        value
    }
    fn add(&mut self, a: E, b: E) -> E {
        a + b
    }
    fn mul(&mut self, a: E, b: E) -> E {
        a * b
    }
    fn index(&mut self, n: usize) -> usize {
        n
    }
    fn index_add(&mut self, a: usize, b: usize) -> Result<usize> {
        self.checked(|_| {
            a.checked_add(b)
                .ok_or(Error::Reduction("component index overflow"))
        })
    }
    fn index_sub(&mut self, a: usize, b: usize) -> Result<usize> {
        self.checked(|_| {
            a.checked_sub(b)
                .ok_or(Error::Reduction("component index underflow"))
        })
    }
    fn less(&mut self, a: usize, b: usize) -> bool {
        a < b
    }
    fn select_name(&mut self, condition: bool, yes: Self::Name, no: Self::Name) -> Self::Name {
        if condition { yes } else { no }
    }
    fn check_equal(&mut self, a: E, b: E) -> Result<()> {
        self.checked(|_| require(a == b, "component equality"))
    }
    fn spawn_transcript(&mut self, proof: usize, [lo, hi]: [E; 2]) -> Result<TranscriptHandle> {
        self.checked(|b| {
            let (bytes, used) = b
                .proofs
                .get_mut(proof)
                .ok_or(Error::Reduction("component proof index"))?;
            *used = true;
            let t = ProofTranscript::new(bytes, b.program_id, Digest::from_halves(lo, hi), true);
            let handle = TranscriptHandle(b.sessions.len());
            b.sessions.push(Session::Open(Box::new(t)));
            Ok(handle)
        })
    }
    fn read_scalar(&mut self, t: &mut TranscriptHandle) -> Result<E> {
        self.checked(|b| Ok(b.transcript(t).next_scalar()?))
    }
    fn sample(&mut self, t: &mut TranscriptHandle) -> E {
        self.transcript(t).sample()
    }
    fn grind(&mut self, t: &mut TranscriptHandle, bits: usize) -> Result<()> {
        self.checked(|b| {
            let bits =
                u32::try_from(bits).map_err(|_| Error::Reduction("component grind width"))?;
            Ok(b.transcript(t).grind_check(bits)?)
        })
    }
    fn round_poly<const N: usize>(
        &mut self,
        t: &mut TranscriptHandle,
        claim: E,
        equality: Option<E>,
    ) -> Result<[E; N]> {
        self.checked(|b| {
            require(N >= 2, "component round coefficient count")?;
            b.transcript(t)
                .sumcheck_round_poly(N, claim, equality)?
                .try_into()
                .map_err(|_| Error::Reduction("component round coefficient count"))
        })
    }
    fn finish_transcript(&mut self, handle: TranscriptHandle) -> Result<()> {
        self.checked(|b| {
            let slot = &mut b.sessions[handle.0];
            let Session::Open(t) = std::mem::replace(slot, Session::Finished(Read::default()))
            else {
                unreachable!("finish consumes the only handle")
            };
            *slot = Session::Finished(t.finish()?);
            Ok(())
        })
    }
    fn alloc(&mut self, length: usize) -> Result<Buffer> {
        self.checked(|_| Buffer::alloc(length))
    }
    fn store(&mut self, h: &mut Buffer, i: usize, value: E) -> Result<()> {
        self.checked(|_| h.store(i, value))
    }
    fn load(&mut self, h: &mut Buffer, i: usize) -> Result<E> {
        self.checked(|_| h.load(i))
    }
    fn call(&mut self, callee: P::Label, args: Args<Self>) -> Result<Args<Self>> {
        let program = self.program;
        self.checked(|b| {
            let (inputs, outputs) = program.signature(callee);
            require(args.layout() == inputs, "component call signature")?;
            let result = program.body(callee, b, args)?;
            require(result.layout() == outputs, "component return signature")?;
            Ok(result)
        })
    }
}

pub type NativeFrame = Frame<E, usize, Buffer, TranscriptHandle>;

fn checked_entry<P: ComponentProgram>(program: &P) -> Result<P::Label> {
    let entry = program.entry();
    let (inputs, outputs) = program.signature(entry);
    require(
        inputs.transcripts == 0 && outputs.transcripts == 0,
        "component entry transcript layout",
    )?;
    Ok(entry)
}

/// Proof inputs are immutable byte slices. Each must be opened, and each spawned
/// handle must be finished. Return the read logs in spawn order.
pub fn run<P: ComponentProgram>(
    program: &P,
    inputs: NativeFrame,
    proofs: &[&[u8]],
) -> Result<(NativeFrame, Vec<Read>)> {
    let mut b = Native {
        program,
        program_id: program.program_id(),
        proofs: proofs.iter().map(|&bytes| (bytes, false)).collect(),
        sessions: Vec::new(),
        rejected: false,
    };
    let result = b.call(checked_entry(program)?, inputs)?;
    require(
        b.proofs.iter().all(|(_, used)| *used),
        "component unused proof input",
    )?;
    let reads = b
        .sessions
        .into_iter()
        .map(|session| match session {
            Session::Finished(read) => Ok(read),
            Session::Open(_) => Err(Error::Reduction("component unfinished transcript")),
        })
        .collect::<Result<_>>()?;
    Ok((result, reads))
}

/// Local register numbers start at zero in each body. Inputs occupy the first
/// registers, in frame order. Each instruction appends its results in order.
/// Buffer and transcript registers share the move-only semantics of their native handles.
#[derive(Clone, Copy, Debug, Serialize)]
#[serde(transparent)]
pub struct Register<T>(usize, #[serde(skip)] PhantomData<T>);

type FieldReg = Register<E>;
type IndexReg = Register<usize>;
type BufferReg = Register<Buffer>;
type TranscriptReg = Register<TranscriptHandle>;
type Operands = Frame<FieldReg, IndexReg, BufferReg, TranscriptReg>;

/// A selected name refers to the result register of a preceding SelectName.
#[derive(Debug, Clone, Copy, Serialize)]
pub enum SymbolicName<C> {
    Fixed(C),
    Selected(Register<C>),
}

impl<C> From<C> for SymbolicName<C> {
    fn from(label: C) -> Self {
        Self::Fixed(label)
    }
}

#[derive(Debug, Serialize)]
pub enum Instruction<C> {
    Literal([u64; 2]),
    Add(FieldReg, FieldReg),
    Mul(FieldReg, FieldReg),
    Index(usize),
    IndexAdd(IndexReg, IndexReg),
    IndexSub(IndexReg, IndexReg),
    Less(IndexReg, IndexReg),
    SelectName(Register<bool>, SymbolicName<C>, SymbolicName<C>),
    CheckEqual(FieldReg, FieldReg),
    SpawnTranscript(IndexReg, [FieldReg; 2]),
    ReadScalar(TranscriptReg),      // successor handle, field value
    Sample(TranscriptReg),          // successor handle, field value
    Grind(TranscriptReg, IndexReg), // successor handle
    RoundPoly(TranscriptReg, usize, FieldReg, Option<FieldReg>), // successor handle, coefficients
    FinishTranscript(TranscriptReg),
    Alloc(IndexReg),
    Store(BufferReg, IndexReg, FieldReg), // successor handle
    Load(BufferReg, IndexReg),            // successor handle, field value
    Call(SymbolicName<C>, Operands),      // results in callee frame order
}

#[derive(Debug, Serialize)]
pub struct Definition<C> {
    pub name: C,
    pub inputs: Layout,
    pub outputs: Layout,
    pub instructions: Vec<Instruction<C>>,
    /// Registers returned to the caller after the last instruction.
    pub results: Operands,
}

#[derive(Debug, Serialize)]
pub struct Extracted<C> {
    pub entry: C,
    /// The four little-endian domain words used by LeanVM's transcript.
    pub program_id: [u64; 4],
    /// Width used by the native implementation's checked index arithmetic.
    pub index_bits: u32,
    pub components: Vec<Definition<C>>,
}

pub struct Extraction<'a, P: ComponentProgram> {
    program: &'a P,
    instructions: Vec<Instruction<P::Label>>,
    name_sources: HashMap<usize, [SymbolicName<P::Label>; 2]>,
    callees: Vec<P::Label>,
    error: Option<&'static str>,
    next: usize,
    // Rust permits dropping a move-only handle. Every live transcript must be returned or finished.
    live_transcripts: usize,
}

impl<P: ComponentProgram> Extraction<'_, P> {
    fn register<T>(&mut self) -> Register<T> {
        let r = Register(self.next, PhantomData);
        self.next += 1;
        r
    }
    fn value<T>(&mut self, op: Instruction<P::Label>) -> Register<T> {
        self.instructions.push(op);
        self.register()
    }
    fn advance<T>(&mut self, handle: &mut Register<T>) -> Register<T> {
        std::mem::replace(handle, self.register())
    }
    fn frame(&mut self, l: Layout) -> Args<Self> {
        Frame {
            fields: (0..l.fields).map(|_| self.register()).collect(),
            indices: (0..l.indices).map(|_| self.register()).collect(),
            buffers: (0..l.buffers).map(|_| self.register()).collect(),
            transcripts: (0..l.transcripts).map(|_| self.register()).collect(),
        }
    }
    /// Schedule the possible definitions of a called name and return those labels.
    fn record_callees(&mut self, name: SymbolicName<P::Label>) -> &[P::Label] {
        let start = self.callees.len();
        let mut pending = vec![name];
        let mut seen = HashSet::new();
        while let Some(source) = pending.pop() {
            match source {
                SymbolicName::Fixed(label) => self.callees.push(label),
                SymbolicName::Selected(r) => {
                    if seen.insert(r.0) {
                        let [yes, no] = self.name_sources[&r.0];
                        pending.extend([no, yes]);
                    }
                }
            }
        }
        &self.callees[start..]
    }
    fn check_static(&mut self, ok: bool, reason: &'static str) -> Result<()> {
        require(ok, reason).inspect_err(|_| self.error = Some(reason))
    }
}

impl<P: ComponentProgram> Backend for Extraction<'_, P> {
    type Label = P::Label;
    type Name = SymbolicName<P::Label>;
    type Field = FieldReg;
    type Index = IndexReg;
    type Predicate = Register<bool>;
    type Buffer = BufferReg;
    type Transcript = TranscriptReg;

    fn literal(&mut self, v: E) -> FieldReg {
        self.value(Instruction::Literal([v.c0, v.c1]))
    }
    fn add(&mut self, a: FieldReg, b: FieldReg) -> FieldReg {
        self.value(Instruction::Add(a, b))
    }
    fn mul(&mut self, a: FieldReg, b: FieldReg) -> FieldReg {
        self.value(Instruction::Mul(a, b))
    }
    fn index(&mut self, n: usize) -> IndexReg {
        self.value(Instruction::Index(n))
    }
    fn index_add(&mut self, a: IndexReg, b: IndexReg) -> Result<IndexReg> {
        Ok(self.value(Instruction::IndexAdd(a, b)))
    }
    fn index_sub(&mut self, a: IndexReg, b: IndexReg) -> Result<IndexReg> {
        Ok(self.value(Instruction::IndexSub(a, b)))
    }
    fn less(&mut self, a: IndexReg, b: IndexReg) -> Register<bool> {
        self.value(Instruction::Less(a, b))
    }
    fn select_name(
        &mut self,
        condition: Register<bool>,
        yes: Self::Name,
        no: Self::Name,
    ) -> Self::Name {
        let r = self.value(Instruction::SelectName(condition, yes, no));
        self.name_sources.insert(r.0, [yes, no]);
        SymbolicName::Selected(r)
    }
    fn check_equal(&mut self, a: FieldReg, b: FieldReg) -> Result<()> {
        self.instructions.push(Instruction::CheckEqual(a, b));
        Ok(())
    }
    fn spawn_transcript(
        &mut self,
        proof: IndexReg,
        digest: [FieldReg; 2],
    ) -> Result<TranscriptReg> {
        self.live_transcripts += 1;
        Ok(self.value(Instruction::SpawnTranscript(proof, digest)))
    }
    fn read_scalar(&mut self, t: &mut TranscriptReg) -> Result<FieldReg> {
        let previous = self.advance(t);
        Ok(self.value(Instruction::ReadScalar(previous)))
    }
    fn sample(&mut self, t: &mut TranscriptReg) -> FieldReg {
        let previous = self.advance(t);
        self.value(Instruction::Sample(previous))
    }
    fn grind(&mut self, t: &mut TranscriptReg, bits: IndexReg) -> Result<()> {
        let previous = self.advance(t);
        self.instructions.push(Instruction::Grind(previous, bits));
        Ok(())
    }
    fn round_poly<const N: usize>(
        &mut self,
        t: &mut TranscriptReg,
        claim: FieldReg,
        equality: Option<FieldReg>,
    ) -> Result<[FieldReg; N]> {
        self.check_static(N >= 2, "component round coefficient count")?;
        let previous = self.advance(t);
        self.instructions
            .push(Instruction::RoundPoly(previous, N, claim, equality));
        Ok(std::array::from_fn(|_| self.register()))
    }
    fn finish_transcript(&mut self, t: TranscriptReg) -> Result<()> {
        self.live_transcripts -= 1;
        self.instructions.push(Instruction::FinishTranscript(t));
        Ok(())
    }
    fn alloc(&mut self, n: IndexReg) -> Result<BufferReg> {
        Ok(self.value(Instruction::Alloc(n)))
    }
    fn store(&mut self, h: &mut BufferReg, i: IndexReg, v: FieldReg) -> Result<()> {
        let previous = self.advance(h);
        self.instructions.push(Instruction::Store(previous, i, v));
        Ok(())
    }
    fn load(&mut self, h: &mut BufferReg, i: IndexReg) -> Result<FieldReg> {
        let previous = self.advance(h);
        self.instructions.push(Instruction::Load(previous, i));
        Ok(self.register())
    }
    fn call(&mut self, callee: Self::Name, args: Args<Self>) -> Result<Args<Self>> {
        let program = self.program;
        let labels = self.record_callees(callee);
        // A name is constructed from one fixed label or a selection between two names.
        let signature = program.signature(labels[0]);
        let valid = args.layout() == signature.0
            && labels
                .iter()
                .all(|&label| program.signature(label) == signature);
        self.check_static(valid, "component call signature")?;
        self.live_transcripts =
            self.live_transcripts - signature.0.transcripts + signature.1.transcripts;
        self.instructions.push(Instruction::Call(callee, args));
        Ok(self.frame(signature.1))
    }
}

/// Record each reachable component once. Each call has one input and result layout.
pub fn extract<P: ComponentProgram>(program: &P) -> Result<Extracted<P::Label>> {
    let entry = checked_entry(program)?;
    let mut components = Vec::new();
    let mut seen = HashSet::new();
    let mut pending = vec![entry];
    while let Some(name) = pending.pop() {
        if !seen.insert(name) {
            continue;
        }
        let (inputs, outputs) = program.signature(name);
        let mut b = Extraction {
            program,
            instructions: Vec::new(),
            name_sources: HashMap::new(),
            callees: Vec::new(),
            error: None,
            next: 0,
            live_transcripts: inputs.transcripts,
        };
        let args = b.frame(inputs);
        let results = program.body(name, &mut b, args)?;
        if let Some(error) = b.error {
            return Err(Error::Reduction(error));
        }
        require(results.layout() == outputs, "component return signature")?;
        require(
            b.live_transcripts == outputs.transcripts,
            "component unfinished transcript",
        )?;
        pending.extend(b.callees);
        components.push(Definition {
            name,
            inputs,
            outputs,
            instructions: b.instructions,
            results,
        });
    }
    Ok(Extracted {
        entry,
        program_id: program.program_id().words(),
        index_bits: usize::BITS,
        components,
    })
}
