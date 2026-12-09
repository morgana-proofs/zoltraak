//! Review API for verifier components. Define each straight-line body once in
//! [`ComponentProgram::body`]. [`run`] evaluates it with LeanVM's transcript. [`extract`]
//! visits each reachable body once, with symbolic inputs and no proof or header.
//! Use `?` on operations that return `Verification` to follow their rejection
//! branch. Extraction records those operations as guards on the success path.

use crate::{
    Digest, E, ErrorPath,
    error::{must_not_happen, transcript_control, unmodeled},
    transcript::ProofTranscript,
};
use serde::Serialize;
use std::{
    collections::{HashMap, HashSet},
    hash::Hash,
    marker::PhantomData,
    ops::ControlFlow::{Break, Continue},
};

/// Positional inputs or results, grouped by type. Calls move both kinds of handle.
#[derive(Debug, Serialize)]
pub struct Frame<F, N, H, T, P> {
    pub fields: Vec<F>,
    pub indices: Vec<N>,
    pub buffers: Vec<H>,
    pub transcripts: Vec<T>,
    pub proofs: Vec<P>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct Layout {
    pub fields: usize,
    pub indices: usize,
    pub buffers: usize,
    pub transcripts: usize,
    pub proofs: usize,
}

impl<F, N, H, T, P> Frame<F, N, H, T, P> {
    fn layout(&self) -> Layout {
        Layout {
            fields: self.fields.len(),
            indices: self.indices.len(),
            buffers: self.buffers.len(),
            transcripts: self.transcripts.len(),
            proofs: self.proofs.len(),
        }
    }
}

pub use super::Verification;

pub type Args<B> = Frame<
    <B as Backend>::Field,
    <B as Backend>::Index,
    <B as Backend>::Buffer,
    <B as Backend>::Transcript,
    <B as Backend>::Proof,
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
    ) -> Verification<Args<B>>;
}

/// Buffer and transcript operations take an exclusive borrow of the selected handle.
/// A component can keep one handle while transferring another in a call.
pub trait Backend: Sized {
    type Label;
    /// A callable name. Lift a fixed program label with `.into()`.
    type Name: Copy + From<Self::Label>;
    type Field: Copy;
    type Index: Copy;
    type Predicate: Copy;
    type Buffer;
    type Proof: Copy;
    type Digest: Copy;
    type Transcript;

    fn literal(&mut self, value: E) -> Self::Field;
    fn add(&mut self, a: Self::Field, b: Self::Field) -> Self::Field;
    fn mul(&mut self, a: Self::Field, b: Self::Field) -> Self::Field;
    fn index(&mut self, n: usize) -> Self::Index;
    fn index_add(&mut self, a: Self::Index, b: Self::Index) -> Self::Index;
    fn index_sub(&mut self, a: Self::Index, b: Self::Index) -> Self::Index;
    fn less(&mut self, a: Self::Index, b: Self::Index) -> Self::Predicate;
    /// Choose a callable name. Every possible target at one call site shares a signature.
    fn select_name(
        &mut self,
        condition: Self::Predicate,
        yes: Self::Name,
        no: Self::Name,
    ) -> Self::Name;
    fn equal(&mut self, a: Self::Field, b: Self::Field) -> Self::Predicate;
    /// Continue only if the predicate holds. Propagate rejection with `?`.
    fn require(&mut self, condition: Self::Predicate) -> Verification<()>;
    fn digest_from_halves(&mut self, lo: Self::Field, hi: Self::Field) -> Self::Digest;
    /// Open a fresh cursor using the supplied Fiat–Shamir IV and public input digest.
    fn spawn_transcript(
        &mut self,
        proof: Self::Proof,
        fiat_shamir_iv: Digest,
        public_input: Self::Digest,
    ) -> Self::Transcript;
    fn read_scalar(&mut self, t: &mut Self::Transcript) -> Verification<Self::Field>;
    fn sample(&mut self, t: &mut Self::Transcript) -> Self::Field;
    fn grind(&mut self, t: &mut Self::Transcript, bits: Self::Index) -> Verification<()>;
    /// Pinned LeanVM sumcheckRoundPoly. The coefficient count is fixed in the body.
    fn round_poly<const N: usize>(
        &mut self,
        t: &mut Self::Transcript,
        claim: Self::Field,
        equality: Option<Self::Field>,
    ) -> Verification<[Self::Field; N]>;
    /// Finish an open transcript. Unconsumed proof bytes reject the proof.
    fn finish_transcript(&mut self, t: &mut Self::Transcript) -> Verification<()>;
    fn alloc(&mut self, length: Self::Index) -> Self::Buffer;
    fn store(&mut self, h: &mut Self::Buffer, i: Self::Index, value: Self::Field);
    fn load(&mut self, h: &mut Self::Buffer, i: Self::Index) -> Self::Field;
    fn call(&mut self, callee: Self::Name, args: Args<Self>) -> Verification<Args<Self>>;
}

#[derive(Debug)]
pub struct Buffer(Vec<Option<E>>);

impl Buffer {
    pub fn alloc(length: usize) -> Self {
        let max_capacity = isize::MAX as usize / std::mem::size_of::<Option<E>>();
        if length > max_capacity {
            must_not_happen(ErrorPath::ComponentBuffer, "buffer capacity overflow");
        }
        let mut cells = Vec::new();
        cells.try_reserve_exact(length).unwrap_or_else(|error| {
            unmodeled(ErrorPath::ComponentBuffer, format_args!("buffer allocation: {error}"))
        });
        cells.resize(length, None);
        Self(cells)
    }

    pub fn store(&mut self, i: usize, value: E) {
        let cell = self.0.get_mut(i).unwrap_or_else(|| {
            must_not_happen(ErrorPath::ComponentBuffer, "store index out of bounds")
        });
        *cell = Some(value);
    }

    pub fn load(&mut self, i: usize) -> E {
        self.0.get(i).unwrap_or_else(|| {
            must_not_happen(ErrorPath::ComponentBuffer, "load index out of bounds")
        }).unwrap_or_else(|| must_not_happen(ErrorPath::ComponentBuffer, "uninitialized cell"))
    }
}

/// A move-only transcript cursor.
pub struct TranscriptHandle<'a> {
    cursor: Option<Box<ProofTranscript<'a>>>,
}

impl std::fmt::Debug for TranscriptHandle<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TranscriptHandle")
            .field("open", &self.cursor.is_some())
            .finish()
    }
}

impl<'a> TranscriptHandle<'a> {
    fn open_cursor(&mut self) -> &mut ProofTranscript<'a> {
        self.cursor.as_deref_mut().unwrap_or_else(|| transcript_already_finished())
    }
}

fn transcript_already_finished() -> ! {
    must_not_happen(ErrorPath::ComponentTranscript, "transcript already finished")
}

pub struct Native<'run, 'a, P> {
    program: &'run P,
    proof_lifetime: PhantomData<&'a [u8]>,
}

impl<'a, P: ComponentProgram> Backend for Native<'_, 'a, P> {
    type Label = P::Label;
    type Name = P::Label;
    type Field = E;
    type Index = usize;
    type Predicate = bool;
    type Buffer = Buffer;
    type Proof = &'a [u8];
    type Digest = Digest;
    type Transcript = TranscriptHandle<'a>;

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
    fn index_add(&mut self, a: usize, b: usize) -> usize {
        a.checked_add(b).unwrap_or_else(|| {
            must_not_happen(ErrorPath::ComponentIndex, "index overflow")
        })
    }
    fn index_sub(&mut self, a: usize, b: usize) -> usize {
        a.checked_sub(b).unwrap_or_else(|| {
            must_not_happen(ErrorPath::ComponentIndex, "index underflow")
        })
    }
    fn less(&mut self, a: usize, b: usize) -> bool {
        a < b
    }
    fn select_name(&mut self, condition: bool, yes: Self::Name, no: Self::Name) -> Self::Name {
        if condition { yes } else { no }
    }
    fn equal(&mut self, a: E, b: E) -> bool {
        a == b
    }
    fn require(&mut self, condition: bool) -> Verification<()> {
        if condition { Continue(()) } else { Break(()) }
    }
    fn digest_from_halves(&mut self, lo: E, hi: E) -> Digest {
        Digest::from_halves(lo, hi)
    }
    fn spawn_transcript(
        &mut self,
        proof: Self::Proof,
        fiat_shamir_iv: Digest,
        public_input: Digest,
    ) -> TranscriptHandle<'a> {
        let t = ProofTranscript::new(proof, fiat_shamir_iv, public_input, true);
        TranscriptHandle { cursor: Some(Box::new(t)) }
    }
    fn read_scalar(&mut self, t: &mut TranscriptHandle<'a>) -> Verification<E> {
        transcript_control(t.open_cursor().next_scalar())
    }
    fn sample(&mut self, t: &mut TranscriptHandle<'a>) -> E {
        t.open_cursor().sample()
    }
    fn grind(&mut self, t: &mut TranscriptHandle<'a>, bits: usize) -> Verification<()> {
        let bits = u32::try_from(bits).unwrap_or_else(|_| {
            must_not_happen(ErrorPath::ComponentTranscript, "component grind width")
        });
        transcript_control(t.open_cursor().grind_check(bits))
    }
    fn round_poly<const N: usize>(
        &mut self,
        t: &mut TranscriptHandle<'a>,
        claim: E,
        equality: Option<E>,
    ) -> Verification<[E; N]> {
        require_or_must_not_happen(N >= 2, ErrorPath::ComponentTranscript, "component round coefficient count");
        let coefficients = transcript_control(t.open_cursor()
            .sumcheck_round_poly(N, claim, equality))?;
        Continue(coefficients.try_into().unwrap_or_else(|_| {
            must_not_happen(ErrorPath::ComponentTranscript, "component round coefficient count")
        }))
    }
    fn finish_transcript(&mut self, handle: &mut TranscriptHandle<'a>) -> Verification<()> {
        let cursor = handle.cursor.take().unwrap_or_else(|| transcript_already_finished());
        transcript_control(cursor.finish()).map_continue(|_| ())
    }
    fn alloc(&mut self, length: usize) -> Buffer {
        Buffer::alloc(length)
    }
    fn store(&mut self, h: &mut Buffer, i: usize, value: E) {
        h.store(i, value);
    }
    fn load(&mut self, h: &mut Buffer, i: usize) -> E {
        h.load(i)
    }
    fn call(&mut self, callee: P::Label, args: Args<Self>) -> Verification<Args<Self>> {
        let (inputs, outputs) = self.program.signature(callee);
        require_or_must_not_happen(args.layout() == inputs, ErrorPath::ComponentCall, "component call signature");
        let result = self.program.body(callee, self, args)?;
        require_or_must_not_happen(result.layout() == outputs, ErrorPath::ComponentCall, "component return signature");
        Continue(result)
    }
}

pub type NativeFrame<'a> = Frame<E, usize, Buffer, TranscriptHandle<'a>, &'a [u8]>;

fn require_or_must_not_happen(ok: bool, path: ErrorPath, detail: &'static str) {
    if !ok { must_not_happen(path, detail); }
}

fn entry_label<P: ComponentProgram>(program: &P) -> P::Label {
    let entry = program.entry();
    let (inputs, outputs) = program.signature(entry);
    require_or_must_not_happen(
        inputs.transcripts == 0 && outputs.transcripts == 0,
        ErrorPath::ComponentCall,
        "component entry transcript layout",
    );
    entry
}

/// Decide whether the entry component accepts the proofs.
#[must_use]
pub fn verify<'a, P: ComponentProgram>(
    program: &P,
    inputs: NativeFrame<'a>,
) -> crate::Predicate {
    run(program, inputs).is_continue()
}

/// Run the entry component and return its outputs on acceptance.
pub fn run<'a, P: ComponentProgram>(
    program: &P,
    inputs: NativeFrame<'a>,
) -> Verification<NativeFrame<'a>> {
    let mut b = Native {
        program,
        proof_lifetime: PhantomData,
    };
    b.call(entry_label(program), inputs)
}

/// Local register numbers start at zero in each body. Inputs occupy the first
/// registers, in frame order. Each instruction appends its results in order.
/// Buffer and transcript registers share the move-only semantics of their native handles.
#[derive(Clone, Copy, Debug, Serialize)]
#[serde(transparent)]
pub struct Register<T>(usize, #[serde(skip)] PhantomData<T>);

type FieldReg = Register<E>;
type IndexReg = Register<usize>;

type ProofRef = Register<&'static [u8]>;
type DigestReg = Register<Digest>;
type BufferReg = Register<Buffer>;
type TranscriptReg = Register<TranscriptHandle<'static>>;
type Operands = Frame<FieldReg, IndexReg, BufferReg, TranscriptReg, ProofRef>;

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
    Equal(FieldReg, FieldReg),
    Require(Register<bool>),
    DigestFromHalves(FieldReg, FieldReg),
    SpawnTranscript(ProofRef, [u64; 4], DigestReg),
    ReadScalar(TranscriptReg),      // successor handle, field value
    Sample(TranscriptReg),          // successor handle, field value
    Grind(TranscriptReg, IndexReg), // successor handle
    RoundPoly(TranscriptReg, usize, FieldReg, Option<FieldReg>), // successor handle, coefficients
    FinishTranscript(TranscriptReg), // successor handle in the finished state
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
    /// Program ID in little-endian words. Each transcript carries its own IV.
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
    next: usize,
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
            proofs: (0..l.proofs).map(|_| self.register()).collect(),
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
}

impl<P: ComponentProgram> Backend for Extraction<'_, P> {
    type Label = P::Label;
    type Name = SymbolicName<P::Label>;
    type Field = FieldReg;
    type Index = IndexReg;
    type Predicate = Register<bool>;
    type Buffer = BufferReg;
    type Proof = ProofRef;
    type Digest = DigestReg;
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
    fn index_add(&mut self, a: IndexReg, b: IndexReg) -> IndexReg {
        self.value(Instruction::IndexAdd(a, b))
    }
    fn index_sub(&mut self, a: IndexReg, b: IndexReg) -> IndexReg {
        self.value(Instruction::IndexSub(a, b))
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
    fn equal(&mut self, a: FieldReg, b: FieldReg) -> Register<bool> {
        self.value(Instruction::Equal(a, b))
    }
    fn require(&mut self, condition: Register<bool>) -> Verification<()> {
        self.instructions.push(Instruction::Require(condition));
        Continue(())
    }
    fn digest_from_halves(&mut self, lo: FieldReg, hi: FieldReg) -> DigestReg {
        self.value(Instruction::DigestFromHalves(lo, hi))
    }
    fn spawn_transcript(
        &mut self,
        proof: ProofRef,
        fiat_shamir_iv: Digest,
        public_input: DigestReg,
    ) -> TranscriptReg {
        self.value(Instruction::SpawnTranscript(proof, fiat_shamir_iv.words(), public_input))
    }
    fn read_scalar(&mut self, t: &mut TranscriptReg) -> Verification<FieldReg> {
        let previous = self.advance(t);
        Continue(self.value(Instruction::ReadScalar(previous)))
    }
    fn sample(&mut self, t: &mut TranscriptReg) -> FieldReg {
        let previous = self.advance(t);
        self.value(Instruction::Sample(previous))
    }
    fn grind(&mut self, t: &mut TranscriptReg, bits: IndexReg) -> Verification<()> {
        let previous = self.advance(t);
        self.instructions.push(Instruction::Grind(previous, bits));
        Continue(())
    }
    fn round_poly<const N: usize>(
        &mut self,
        t: &mut TranscriptReg,
        claim: FieldReg,
        equality: Option<FieldReg>,
    ) -> Verification<[FieldReg; N]> {
        require_or_must_not_happen(N >= 2, ErrorPath::ComponentExtraction, "component round coefficient count");
        let previous = self.advance(t);
        self.instructions
            .push(Instruction::RoundPoly(previous, N, claim, equality));
        Continue(std::array::from_fn(|_| self.register()))
    }
    fn finish_transcript(&mut self, t: &mut TranscriptReg) -> Verification<()> {
        let previous = self.advance(t);
        self.instructions.push(Instruction::FinishTranscript(previous));
        Continue(())
    }
    fn alloc(&mut self, n: IndexReg) -> BufferReg {
        self.value(Instruction::Alloc(n))
    }
    fn store(&mut self, h: &mut BufferReg, i: IndexReg, v: FieldReg) {
        let previous = self.advance(h);
        self.instructions.push(Instruction::Store(previous, i, v));
    }
    fn load(&mut self, h: &mut BufferReg, i: IndexReg) -> FieldReg {
        let previous = self.advance(h);
        self.instructions.push(Instruction::Load(previous, i));
        self.register()
    }
    fn call(&mut self, callee: Self::Name, args: Args<Self>) -> Verification<Args<Self>> {
        let program = self.program;
        let labels = self.record_callees(callee);
        // A name is constructed from one fixed label or a selection between two names.
        let signature = program.signature(labels[0]);
        let valid = args.layout() == signature.0
            && labels
                .iter()
                .all(|&label| program.signature(label) == signature);
        require_or_must_not_happen(valid, ErrorPath::ComponentExtraction, "component call signature");
        self.instructions.push(Instruction::Call(callee, args));
        Continue(self.frame(signature.1))
    }
}

/// Record each reachable component once. Each call has one input and result layout.
pub fn extract<P: ComponentProgram>(program: &P) -> Extracted<P::Label> {
    let entry = entry_label(program);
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
            next: 0,
        };
        let args = b.frame(inputs);
        let Continue(results) = program.body(name, &mut b, args) else {
            must_not_happen(ErrorPath::ComponentExtraction, "symbolic body returned before its outputs");
        };
        require_or_must_not_happen(results.layout() == outputs, ErrorPath::ComponentExtraction, "component return signature");
        pending.extend(b.callees);
        components.push(Definition {
            name,
            inputs,
            outputs,
            instructions: b.instructions,
            results,
        });
    }
    Extracted {
        entry,
        program_id: program.program_id().words(),
        index_bits: usize::BITS,
        components,
    }
}
