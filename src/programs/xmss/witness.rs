use super::circuit::{self as c, Locals};
use super::{Claim, XmssProgram};
use crate::compiler::Word;
use crate::description::WordSource;
use crate::prover::{
    Execution,
    witness::{ComponentWitness, DenseWitness},
};
use crate::{Error, Result, Statement};
use lean_xmss::{LeanXmssSignature, internals as native};

type Digest = [u8; 16];

fn words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .as_chunks::<8>()
        .0
        .iter()
        .map(|b| u64::from_le_bytes(*b))
        .collect()
}
fn digest(state: &[u64]) -> Digest {
    let mut out = [0; 16];
    out[..8].copy_from_slice(&state[0].to_le_bytes());
    out[8..].copy_from_slice(&state[1].to_le_bytes());
    out
}
fn set(frame: &mut [u64], slots: &[Word], values: &[u64]) {
    assert_eq!(slots.len(), values.len());
    for (word, &value) in slots.iter().zip(values) {
        frame[word.0 as usize] = value;
    }
}

enum Frame {
    Ready(DenseWitness),
    #[cfg(feature = "flock")]
    Keccak(Box<KeccakRequest>),
}
#[cfg(feature = "flock")]
struct KeccakRequest {
    input: Option<[u64; 25]>,
    output: Vec<u64>,
    parameters: Vec<u64>,
}
#[cfg(feature = "flock")]
impl KeccakRequest {
    fn write(&self, emit: impl FnMut(usize, &[u64])) -> crate::compiler::WitnessAux {
        match &self.input {
            Some(input) => super::super::keccak_flock::write_parameters(
                input,
                &self.output,
                &self.parameters,
                emit,
            ),
            None => super::super::keccak_flock::write_short(&self.output, &self.parameters, emit),
        }
    }
}

struct Solver<'a> {
    model: &'a XmssProgram,
    // Only these frames cross the worker boundary. Component provers stay local
    // to the caller, following Execution::spawn_batch's existing contract.
    frames: Vec<Vec<Frame>>,
}
impl Solver<'_> {
    fn new(model: &XmssProgram) -> Solver<'_> {
        Solver {
            model,
            frames: (0..model.program.components.len())
                .map(|_| Vec::new())
                .collect(),
        }
    }
    fn push(&mut self, id: usize, witness: DenseWitness) {
        self.frames[id].push(Frame::Ready(witness));
    }
    fn frame(&self, id: usize, args: &[u64]) -> Vec<u64> {
        match &self.model.functions[id].plan {
            Some(plan) => plan.allocate(args),
            None => args.to_vec(),
        }
    }
    fn complete(&self, id: usize, frame: &mut [u64]) {
        if let Some(plan) = &self.model.functions[id].plan {
            plan.complete(frame);
        }
    }
    fn complete_retained(&self, id: usize, frame: &mut [u64]) -> crate::compiler::WitnessAux {
        self.model.functions[id]
            .plan
            .as_ref()
            .map_or_else(crate::compiler::WitnessAux::default, |plan| {
                plan.complete_retained(frame)
            })
    }
    fn calls(&self, id: usize, frame: &[u64]) -> Vec<(usize, Vec<u64>)> {
        let read = |source: &WordSource| source.evaluate(frame);
        self.model.program.components[id]
            .left
            .iter()
            .map(|port| {
                assert_eq!(read(&port[0]), 0);
                (
                    read(&port[1]) as usize,
                    port[2..].iter().map(read).collect(),
                )
            })
            .collect()
    }
    fn add(&mut self, id: usize, mut frame: Vec<u64>) {
        let aux = self.complete_retained(id, &mut frame);
        // The controller already holds the native hash result. Materialize its
        // common short-permutation frame from the actual circuit call, avoiding
        // a second implementation of the address and padding conventions.
        for (target, args) in self.calls(id, &frame) {
            if target == c::SHORT {
                self.permutation(target, args);
            }
        }
        self.push(id, DenseWitness::completed(frame, aux));
    }

    fn permutation(&mut self, id: usize, arguments: Vec<u64>) {
        #[cfg(feature = "flock")]
        if id == c::SHORT || id == c::FULL {
            if id == c::SHORT {
                assert_eq!(arguments.len(), 11);
                self.frames[id].push(Frame::Keccak(Box::new(KeccakRequest {
                    input: None,
                    output: arguments[9..11].to_vec(),
                    parameters: arguments[..9].to_vec(),
                })));
            } else {
                assert_eq!(arguments.len(), 70);
                let input = std::array::from_fn(|lane| {
                    arguments[3 + lane] ^ if lane < 17 { arguments[28 + lane] } else { 0 }
                });
                self.frames[id].push(Frame::Keccak(Box::new(KeccakRequest {
                    input: Some(input),
                    output: arguments[45..70].to_vec(),
                    parameters: [arguments[..3].to_vec(), arguments[28..45].to_vec()].concat(),
                })));
            }
            return;
        }
        let mut frame = self.frame(id, &arguments);
        self.complete(id, &mut frame);
        let Locals::Keccak { input, output } = &self.model.functions[id].locals else {
            unreachable!()
        };
        let state_in: [u64; 25] = std::array::from_fn(|i| frame[input[i].0 as usize]);
        let mut state_out = state_in;
        keccak256::keccak_f(&mut state_out);
        set(&mut frame, output, &state_out);
        let aux = self.complete_retained(id, &mut frame);
        self.push(
            c::PERMUTATION,
            super::super::keccak::permutation_witness(
                state_out.into_iter().chain(state_in).collect(),
            ),
        );
        self.push(id, DenseWitness::completed(frame, aux));
    }

    fn wots(
        &mut self,
        address: usize,
        pp: &Digest,
        layer: usize,
        e: u32,
        message: &[u8],
        signature: &native::LayerSignature,
    ) -> Digest {
        let context = u64::from(e) | ((layer as u64) << 32);
        let encoded = tracing::info_span!("Keccak evaluation")
            .in_scope(|| native::message_digest(pp, layer, e, signature.randomizer(), message));
        let codeword = std::array::from_fn::<_, 58, _>(|i| (encoded[i / 4] >> (2 * (i % 4))) & 3);
        let mut routes = Vec::with_capacity(58);
        let mut ends = [[0; 16]; 58];
        for i in 0..58 {
            let from = codeword[i] as usize;
            let mut route = vec![signature.chain_values()[i]];
            for step in from..3 {
                route.push(
                    tracing::info_span!("Keccak evaluation").in_scope(|| {
                        native::chain(pp, layer, e, i, step, 1, *route.last().unwrap())
                    }),
                );
            }
            ends[i] = *route.last().unwrap();
            routes.push(route);
        }
        let mut control = vec![(address as u64) << 5 | (layer as u64) << 4];
        control.extend(words(pp));
        control.push(context);
        control.extend(words(&encoded));
        control.extend([0; 4]); // checksum, pending word, expected leaf.
        let mut state = [0u64; 25];
        let mut blocks = Vec::with_capacity(8);
        for block in 0..8 {
            let mut frame = self.frame(c::WOTS_BLOCK, &control);
            let Locals::WotsBlock {
                values,
                ends: end_slots,
            } = &self.model.functions[c::WOTS_BLOCK].locals
            else {
                unreachable!()
            };
            let start = c::CHAIN_STARTS[block];
            let count = c::CHAIN_COUNTS[block];
            set(
                &mut frame,
                &values[..2 * count],
                &words(signature.chain_values()[start..start + count].as_flattened()),
            );
            set(
                &mut frame,
                &end_slots[..2 * count],
                &words(ends[start..start + count].as_flattened()),
            );
            self.complete(c::WOTS_BLOCK, &mut frame);
            let calls = self.calls(c::WOTS_BLOCK, &frame);
            // Slots outside this block's message are terminal, equal-value
            // chain calls. They introduce no permutations or signature words.
            for (target, args) in &calls[count..9] {
                assert_eq!(*target, c::CHAIN + 3);
                self.add(*target, self.frame(*target, args));
            }
            let (formatter, args) = &calls[10];
            assert_eq!(*formatter, c::FORMATTERS[block]);
            assert_eq!(args[0], 0);
            let mut format_frame = self.frame(*formatter, &args[1..]);
            self.complete(*formatter, &mut format_frame);
            let permutation = self.calls(*formatter, &format_frame).remove(0);
            assert_eq!((permutation.0, permutation.1[0]), (c::FULL, 0));
            let args = &permutation.1;
            let mut permutation_frame = args[1..4].to_vec();
            permutation_frame.extend(state);
            permutation_frame.extend_from_slice(&args[4..]);
            for (out, &rate) in state.iter_mut().zip(&args[4..]) {
                *out ^= rate;
            }
            tracing::info_span!("Keccak evaluation").in_scope(|| keccak256::keccak_f(&mut state));
            permutation_frame.extend(state);
            self.permutation(c::FULL, permutation_frame);
            self.add(*formatter, format_frame);
            assert_eq!(calls[9].1[0], 0);
            control = calls[9].1[1..].to_vec();
            blocks.push(frame);
        }
        let leaf = digest(&state);
        let leaf_words = words(&leaf);
        for mut frame in blocks {
            frame[8..10].copy_from_slice(&leaf_words);
            self.add(c::WOTS_BLOCK, frame);
        }
        control[8..10].copy_from_slice(&leaf_words);
        let mut done = self.frame(c::WOTS_DONE, &control);
        let Locals::State { state: slots } = &self.model.functions[c::WOTS_DONE].locals else {
            unreachable!()
        };
        set(&mut done, slots, &state);
        self.add(c::WOTS_DONE, done);

        let mut args = vec![address as u64];
        args.extend(words(pp));
        args.push(context);
        args.extend(words(message));
        args.resize(8, 0);
        args.extend(leaf_words);
        let mut root = self.frame(c::WOTS, &args);
        let Locals::Wots { randomizer, digest } = &self.model.functions[c::WOTS].locals else {
            unreachable!()
        };
        set(&mut root, randomizer, &words(signature.randomizer()));
        set(&mut root, digest, &words(&encoded));
        self.add(c::WOTS, root);

        for i in 0..58 {
            let start = codeword[i] as usize;
            for (offset, value) in routes[i].iter().enumerate() {
                let position = start + offset;
                let ctx = context | ((i as u64) << 33) | ((position as u64) << 39);
                let mut args = words(pp);
                args.push(ctx);
                args.extend(words(value));
                args.extend(words(&ends[i]));
                let mut frame = self.frame(c::CHAIN + position, &args);
                if position < 3 {
                    let Locals::Chain { next } = &self.model.functions[c::CHAIN + position].locals
                    else {
                        unreachable!()
                    };
                    set(&mut frame, next, &words(&routes[i][offset + 1]));
                }
                self.add(c::CHAIN + position, frame);
            }
        }
        leaf
    }

    fn path(
        &mut self,
        pp: &Digest,
        layer: usize,
        e: u32,
        leaf: Digest,
        siblings: &[Digest; 16],
        expected: Option<Digest>,
    ) -> Digest {
        let (mut index, mut value) = (e, leaf);
        let mut steps = Vec::with_capacity(16);
        for (level, sibling) in siblings.iter().enumerate() {
            let children = if index & 1 == 0 {
                [value, *sibling]
            } else {
                [*sibling, value]
            };
            let next = tracing::info_span!("Keccak evaluation").in_scope(|| {
                native::th(
                    pp,
                    &native::tweak(
                        native::TWEAK_NODE,
                        native::layer_hi(layer, (level + 1) as u32),
                        index >> 1,
                    ),
                    children.as_flattened(),
                )
            });
            steps.push((index, value, *sibling, next));
            index >>= 1;
            value = next;
        }
        let expected = expected.unwrap_or(value);
        for (level, (index, current, sibling, next)) in steps.into_iter().enumerate() {
            let context = u64::from(index) | ((layer as u64) << 32) | ((level as u64) << 33);
            let mut args = words(pp);
            args.push(context);
            args.extend(words(&current));
            args.extend(words(&expected));
            let mut frame = self.frame(c::PATH, &args);
            let Locals::Path {
                sibling: slots,
                next: next_slots,
            } = &self.model.functions[c::PATH].locals
            else {
                unreachable!()
            };
            set(&mut frame, slots, &words(&sibling));
            set(&mut frame, next_slots, &words(&next));
            self.add(c::PATH, frame);
        }
        let context = u64::from(e >> 16) | ((layer as u64) << 32) | (16u64 << 33);
        let mut args = words(pp);
        args.push(context);
        args.extend(words(&value));
        args.extend(words(&expected));
        let frame = self.frame(c::PATH_DONE, &args);
        self.add(c::PATH_DONE, frame);
        value
    }

    fn verify(&mut self, address: usize, claim: &Claim, signature: &LeanXmssSignature) {
        let pp: Digest = claim.public_key[16..].try_into().unwrap();
        let root: Digest = claim.public_key[..16].try_into().unwrap();
        let index = signature.leaf_index();
        let bottom = native::sig_bottom(signature);
        let top = native::sig_top(signature);
        let bottom_leaf = self.wots(address, &pp, 0, index, &claim.message, bottom);
        let bottom_root = self.path(&pp, 0, index, bottom_leaf, bottom.path(), None);
        let top_leaf = self.wots(address, &pp, 1, index >> 16, &bottom_root, top);
        self.path(&pp, 1, index >> 16, top_leaf, top.path(), Some(root));
        let mut frame = self.frame(c::VERIFY, &[address as u64]);
        let Locals::Verify {
            public_key,
            message,
            index: slot,
            bottom_leaf: bl,
            bottom_root: br,
            top_leaf: tl,
        } = &self.model.functions[c::VERIFY].locals
        else {
            unreachable!()
        };
        set(&mut frame, public_key, &words(&claim.public_key));
        set(&mut frame, message, &words(&claim.message));
        set(&mut frame, &[*slot], &[u64::from(index)]);
        set(&mut frame, bl, &words(&bottom_leaf));
        set(&mut frame, br, &words(&bottom_root));
        set(&mut frame, tl, &words(&top_leaf));
        self.add(c::VERIFY, frame);
    }
}

impl XmssProgram {
    /// Signatures are prover witnesses; only the claims become read-once public cells.
    /// Invalid signatures may produce an execution, whose proof must fail verification.
    pub fn solve(
        &self,
        claims: &[Claim],
        signatures: &[LeanXmssSignature],
    ) -> Result<(Statement, Execution)> {
        let _span = tracing::info_span!("Solve XMSS").entered();
        if claims.len() != signatures.len() || claims.len() > u32::MAX as usize {
            return Err(Error::Statement("XMSS batch shape"));
        }
        let mut solver = Solver::new(self);
        let mut root = solver.frame(c::ROOT, &[claims.len() as u64]);
        let Locals::Root { done } = &self.functions[c::ROOT].locals else {
            unreachable!()
        };
        done.write(&mut root, claims.is_empty() as u64);
        solver.add(c::ROOT, root);
        let dispatcher = tracing::dispatcher::get_default(Clone::clone);
        let mut batches = tracing::info_span!("XMSS signatures").in_scope(|| {
            // The donor collector returns results in input order, independently
            // of which worker finishes first. No cryptographic kernel changes.
            parallel::map_collect(claims.len(), |i| {
                tracing::dispatcher::with_default(&dispatcher, || {
                    let mut solver = Solver::new(self);
                    let mut frame = solver.frame(c::BATCH, &[i as u64, (claims.len() - i) as u64]);
                    let Locals::Batch { remaining, done } = &self.functions[c::BATCH].locals else {
                        unreachable!()
                    };
                    frame[remaining.0 as usize] = (claims.len() - i - 1) as u64;
                    done.write(&mut frame, (i + 1 == claims.len()) as u64);
                    solver.add(c::BATCH, frame);
                    solver.verify(i, &claims[i], &signatures[i]);
                    solver.frames
                })
            })
        });
        let frame = solver.frame(c::BATCH_DONE, &[claims.len() as u64, 0]);
        solver.add(c::BATCH_DONE, frame);
        let mut frames = solver.frames;
        for (component, rows) in frames.iter_mut().enumerate() {
            rows.extend(batches.iter_mut().flat_map(|b| b[component].drain(..)));
        }
        let counts = frames
            .iter()
            .map(|rows| {
                u32::try_from(rows.len()).map_err(|_| Error::Statement("XMSS component count"))
            })
            .collect::<Result<Vec<_>>>()?;
        let statement = Statement {
            counts,
            public_input: vec![claims.len() as u64],
            initial_ram: Vec::new(),
            final_ram: Vec::new(),
            read_once: claims.iter().map(Claim::words).collect(),
            log_inv_rate: 1,
        };
        let _layout = self.compiled.layout(&statement)?;
        let mut execution = Execution::new(&self.compiled);
        #[cfg(feature = "flock")]
        assemble_shared(&self.program, &mut execution, frames, &statement, &_layout);
        #[cfg(not(feature = "flock"))]
        for (state, rows) in execution.components.iter_mut().zip(frames) {
            state.instances = rows
                .into_iter()
                .map(|frame| match frame {
                    Frame::Ready(w) => Box::new(w) as Box<dyn ComponentWitness>,
                })
                .collect();
        }
        Ok((statement, execution))
    }
}

#[cfg(feature = "flock")]
fn assemble_shared(
    program: &crate::Program,
    execution: &mut Execution,
    frames: Vec<Vec<Frame>>,
    statement: &Statement,
    layout: &crate::description::Layout,
) {
    use crate::prover::witness::{CommittedStack, SharedFrame};
    use primitives::field::F64;
    use std::sync::{Arc, atomic::AtomicBool};
    let _span = tracing::info_span!("XMSS assembly").entered();
    let lane = 1usize << (layout.stack_log - leanvm_verifier::INITIAL_FOLDING_FACTOR);
    let padded = layout.words.next_multiple_of(lane);
    let mut data = Vec::<F64>::with_capacity(padded);
    let columns = program
        .components
        .iter()
        .zip(&statement.counts)
        .enumerate()
        .map(|(c, (component, &count))| {
            let mut columns = vec![(0, 0); component.witness_words as usize];
            for block in crate::description::instance_blocks(columns.len()) {
                for word in block.start..block.start + block.count() {
                    columns[word] = (
                        layout.offsets[c] + block.start * count as usize + word - block.start,
                        block.count(),
                    );
                }
            }
            Arc::<[(usize, usize)]>::from(columns)
        })
        .collect::<Vec<_>>();
    let destination = parallel::SendPtr(data.spare_capacity_mut().as_mut_ptr().cast::<F64>());
    let generated = frames
        .iter()
        .enumerate()
        .map(|(c, rows)| {
            parallel::map_collect(rows.len(), |i| {
                let emit = |mut word: usize, mut values: &[u64]| {
                    while !values.is_empty() {
                        let (offset, stride) = columns[c][word];
                        // Dyadic blocks begin at multiples of their widths.
                        let n = values.len().min(stride - (word & (stride - 1)));
                        // SAFETY: component offsets partition the stack. Each
                        // task owns one instance, and this range stays within
                        // one of its disjoint contiguous dyadic word blocks.
                        unsafe {
                            std::ptr::copy_nonoverlapping(
                                values.as_ptr(),
                                destination.add(offset + i * stride).cast::<u64>(),
                                n,
                            );
                        }
                        word += n;
                        values = &values[n..];
                    }
                };
                match &rows[i] {
                    Frame::Ready(w) => {
                        assert_eq!(w.words().len(), columns[c].len());
                        emit(0, primitives::cast_slice(w.words()));
                        None
                    }
                    Frame::Keccak(request) => {
                        assert_eq!(columns[c].len(), super::super::keccak_flock::WORDS);
                        Some(request.write(emit))
                    }
                }
            })
        })
        .collect::<Vec<_>>();
    // SAFETY: ready frames write every declared word. Native generation writes
    // exactly Y[25], parameters[20], output[25], pin/mode[1], and chi[600],
    // covering all 671 words. Tasks own disjoint ranges and have joined. Only
    // the public PCS tail remains, initialized to zero before publishing.
    unsafe {
        std::ptr::write_bytes(destination.add(layout.words), 0, padded - layout.words);
        data.set_len(padded);
    }
    let data = Arc::new(data);
    let dirty = Arc::new(AtomicBool::new(false));
    for (c, (rows, generated)) in frames.into_iter().zip(generated).enumerate() {
        execution.components[c].instances = rows
            .into_iter()
            .zip(generated)
            .enumerate()
            .map(|(row, (frame, aux))| {
                let shared = SharedFrame {
                    data: data.clone(),
                    columns: columns[c].clone(),
                    row,
                    dirty: dirty.clone(),
                };
                let witness = match frame {
                    Frame::Ready(w) => w.bind_shared(shared),
                    Frame::Keccak(_) => {
                        DenseWitness::from_shared(shared, aux.expect("generated Keccak operands"))
                    }
                };
                Box::new(witness) as Box<dyn ComponentWitness>
            })
            .collect();
    }
    execution.install_committed_stack(CommittedStack {
        data,
        columns,
        counts: statement.counts.clone(),
        dirty,
    });
}
