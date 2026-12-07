//! Witness boundary dependencies derived from a lowered component.

use std::collections::{BTreeMap, BTreeSet};

use super::{
    Kernel, Source, Word,
    execute::{Instruction, WordOp},
};

/// Identifies one packed input within a component instance.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct InputId(pub usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputKind {
    Arguments,
    Reply { step: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WitnessInput {
    pub id: InputId,
    pub kind: InputKind,
    pub words: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessOutput {
    Advice {
        site: &'static str,
        context_words: usize,
        reply: InputId,
    },
    Call {
        /// A constant target, or a target computed by the output group.
        target: Option<u64>,
        arguments: usize,
        reply: InputId,
    },
    Return {
        words: usize,
    },
    CommittedFrame {
        words: usize,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub struct WitnessStep {
    /// Index in `WitnessGraph::steps`.
    pub id: usize,
    pub output: WitnessOutput,
    /// External inputs needed to produce this output.
    pub preimage: Vec<InputId>,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct WitnessGraph {
    pub inputs: Vec<WitnessInput>,
    /// Requests and outputs in the lowered host protocol.
    pub steps: Vec<WitnessStep>,
    /// Witness values grouped by preimage after resolving legacy host replies.
    pub groups: Vec<WitnessGroup>,
    /// Output groups with call replies retained as inputs. Calls can execute
    /// independently here, so any shared effects must use explicit ports.
    pub output_groups: Vec<WitnessGroup>,
    /// Computations shared by the output groups of one component instance.
    pub compute_groups: Vec<WitnessComputeGroup>,
}

/// Instructions with one input preimage, in kernel order. They write to the
/// component instance's private register cache. A group may read values from
/// groups with a strict subset of its preimage, so run ready compute groups
/// before publishing outputs, in the order given by the graph.
#[derive(Debug, PartialEq, Eq)]
pub struct WitnessComputeGroup {
    pub preimage: Vec<InputId>,
    /// Indices in the lowered kernel's instruction stream.
    pub instructions: Vec<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessImage {
    /// Publishes the call or advice request at this index in `steps`.
    Request(usize),
    ReturnedWord(usize),
    CommittedWord(usize),
    Frame,
}

/// Values with the same preimage at the scheduler boundary. Legacy calls
/// and advice are resolved within a kernel and contribute their dependencies.
#[derive(Debug, PartialEq, Eq)]
pub struct WitnessGroup {
    pub preimage: Vec<InputId>,
    pub images: Vec<WitnessImage>,
}

impl WitnessGroup {
    /// The current call ABI exports a complete frame in one compiled job.
    pub fn completes_frame(&self) -> bool {
        self.images.contains(&WitnessImage::Frame)
    }
}

type Preimage = BTreeSet<InputId>;

fn words(registers: &[Preimage], inputs: impl IntoIterator<Item = Word>) -> Preimage {
    inputs
        .into_iter()
        .filter_map(|word| match word.0 {
            Source::Constant(_) => None,
            Source::Register(i) => Some(&registers[i as usize]),
        })
        .flatten()
        .copied()
        .collect()
}

impl WitnessGraph {
    fn input(&mut self, kind: InputKind, words: usize) -> InputId {
        let id = InputId(self.inputs.len());
        self.inputs.push(WitnessInput { id, kind, words });
        id
    }

    fn step(&mut self, output: WitnessOutput, preimage: Preimage) {
        let id = self.steps.len();
        self.steps.push(WitnessStep {
            id,
            output,
            preimage: preimage.into_iter().collect(),
        });
    }

    fn group_images(&mut self, kernel: &Kernel, registers: &[Preimage]) {
        let mut resolved: Vec<Preimage> = Vec::with_capacity(self.inputs.len());
        for input in &self.inputs {
            let preimage = match input.kind {
                InputKind::Arguments => Preimage::from([input.id]),
                InputKind::Reply { step } => self.steps[step]
                    .preimage
                    .iter()
                    .flat_map(|id| resolved[id.0].iter().copied())
                    .collect(),
            };
            resolved.push(preimage);
        }
        let mut groups: BTreeMap<Vec<InputId>, Vec<WitnessImage>> = BTreeMap::new();
        let mut add = |image, dependencies: &Preimage| {
            let preimage: Preimage = dependencies
                .iter()
                .flat_map(|id| resolved[id.0].iter().copied())
                .collect();
            groups
                .entry(preimage.into_iter().collect())
                .or_default()
                .push(image);
        };
        for (index, &output) in kernel.outputs.iter().enumerate() {
            add(WitnessImage::ReturnedWord(index), &words(registers, [output]));
        }
        for (index, &column) in kernel.columns.iter().enumerate() {
            add(WitnessImage::CommittedWord(index), &registers[column]);
        }
        if kernel.columns.is_empty() {
            add(WitnessImage::CommittedWord(0), &Preimage::new());
        }
        // Finishing the legacy kernel also produces its return values and
        // completes the ordered host effects, even if they occupy no frame slots.
        let completion = self.steps[self.steps.len() - 2..]
            .iter()
            .flat_map(|step| step.preimage.iter().copied())
            .chain(self.inputs.iter().filter_map(|input| {
                (input.kind == InputKind::Arguments).then_some(input.id)
            }))
            .collect();
        add(WitnessImage::Frame, &completion);
        self.groups = groups
            .into_iter()
            .map(|(preimage, images)| WitnessGroup { preimage, images })
            .collect();
    }

    fn group_scheduled_outputs(
        &mut self,
        kernel: &Kernel,
        registers: &[Preimage],
        requests: Vec<(usize, Preimage)>,
    ) {
        let mut groups: BTreeMap<Vec<InputId>, Vec<WitnessImage>> = BTreeMap::new();
        let mut add = |image, preimage: Preimage| {
            groups.entry(preimage.into_iter().collect()).or_default().push(image);
        };
        for (step, preimage) in requests {
            add(WitnessImage::Request(step), preimage);
        }
        for (index, &output) in kernel.outputs.iter().enumerate() {
            add(WitnessImage::ReturnedWord(index), words(registers, [output]));
        }
        // Keep the frame internal until every request has completed, including
        // calls with no returned words.
        let completion = kernel.columns
            .iter()
            .flat_map(|&column| registers[column].iter().copied())
            .chain(self.inputs.iter().map(|input| input.id))
            .collect();
        add(WitnessImage::Frame, completion);
        self.output_groups = groups
            .into_iter()
            .map(|(preimage, images)| WitnessGroup { preimage, images })
            .collect();
    }
}

impl Kernel {
    /// Finds preimages at the witness boundary. Private registers contribute
    /// dependencies to outputs and stay out of the scheduler's port index.
    pub fn witness_graph(&self) -> WitnessGraph {
        let mut graph = WitnessGraph::default();
        let mut registers = vec![Preimage::new(); self.registers];
        // Legacy requests can share mutable host state, including transcript cursors.
        let mut previous_reply = None;
        let mut previous_advice_reply = None;
        let mut scheduled_requests = Vec::new();
        let mut computations = BTreeMap::<Vec<InputId>, Vec<usize>>::new();
        if self.inputs != 0 {
            let arguments = graph.input(InputKind::Arguments, self.inputs);
            for register in &mut registers[..self.inputs] {
                register.insert(arguments);
            }
        }

        for (index, instruction) in self.code.iter().enumerate() {
            match instruction {
                Instruction::Field(apply) => {
                    let mut dependencies = words(
                        &registers,
                        apply
                            .a
                            .terms
                            .iter()
                            .map(|&(index, _)| Word::slot(index as usize)),
                    );
                    if let super::affine::Op::Product(other) = &apply.op {
                        dependencies.extend(words(
                            &registers,
                            other.terms.iter().map(|&(index, _)| Word::slot(index as usize)),
                        ));
                    }
                    registers[apply.out.clone()].fill(dependencies);
                }
                Instruction::Word(out, operation) => {
                    let inputs = match *operation {
                        WordOp::Xor(a, b)
                        | WordOp::And(a, b)
                        | WordOp::Add(a, b)
                        | WordOp::Add32(a, b)
                        | WordOp::Mul64(a, b) => [a, b],
                        WordOp::Mask(bit, word) => [bit.word, word],
                        WordOp::Decode(word, _)
                        | WordOp::RotateLeft(word, _)
                        | WordOp::Slice(word, ..) => [word, Word::constant(0)],
                    };
                    registers[*out] = words(&registers, inputs);
                }
                Instruction::BitAnd(out, a, b) => {
                    // A packed register also retains the dependencies of earlier lanes.
                    let dependencies = words(&registers, [a.word, b.word]);
                    registers[out.word.register()].extend(dependencies);
                }
                Instruction::Pack(out, bits) => {
                    registers[*out] = words(&registers, bits.iter().map(|bit| bit.word));
                }
                Instruction::Lookup(out, index, _) => {
                    registers[*out] = words(&registers, [*index]);
                }
                Instruction::Mul128(out, a, b) => {
                    let dependencies = words(&registers, a.iter().chain(b).copied());
                    registers[*out..*out + 2].fill(dependencies);
                }
                Instruction::StaticAdvice(_, _, inputs, dest) => {
                    let dependencies = words(&registers, inputs.iter().copied());
                    registers[dest.clone()].fill(dependencies);
                }
                Instruction::Advice(site, context, dest) => {
                    let reply = graph.input(
                        InputKind::Reply { step: graph.steps.len() },
                        dest.len(),
                    );
                    let mut dependencies = words(&registers, context.iter().copied());
                    let mut scheduled_dependencies = dependencies.clone();
                    scheduled_dependencies.extend(previous_advice_reply.replace(reply));
                    scheduled_requests.push((graph.steps.len(), scheduled_dependencies));
                    dependencies.extend(previous_reply.replace(reply));
                    graph.step(
                        WitnessOutput::Advice {
                            site,
                            context_words: context.len(),
                            reply,
                        },
                        dependencies,
                    );
                    registers[dest.clone()].fill(Preimage::from([reply]));
                }
                Instruction::Call(target, args, dest) => {
                    let reply = graph.input(
                        InputKind::Reply { step: graph.steps.len() },
                        dest.len(),
                    );
                    let mut dependencies =
                        words(&registers, std::iter::once(*target).chain(args.iter().copied()));
                    scheduled_requests.push((graph.steps.len(), dependencies.clone()));
                    dependencies.extend(previous_reply.replace(reply));
                    graph.step(
                        WitnessOutput::Call {
                            target: match target.0 {
                                Source::Constant(value) => Some(value),
                                Source::Register(_) => None,
                            },
                            arguments: args.len(),
                            reply,
                        },
                        dependencies,
                    );
                    registers[dest.clone()].fill(Preimage::from([reply]));
                }
            }
            let register = match instruction {
                Instruction::Field(apply) => apply.out.start,
                Instruction::Word(out, _)
                | Instruction::Pack(out, _)
                | Instruction::Lookup(out, ..)
                | Instruction::Mul128(out, ..) => *out,
                Instruction::BitAnd(out, ..) => out.word.register(),
                Instruction::StaticAdvice(_, _, _, dest) if !dest.is_empty() => dest.start,
                Instruction::StaticAdvice(_, _, inputs, _) => {
                    computations
                        .entry(words(&registers, inputs.iter().copied()).into_iter().collect())
                        .or_default()
                        .push(index);
                    continue;
                }
                Instruction::Advice(_, _, _)
                | Instruction::Call(_, _, _) => continue,
            };
            computations
                .entry(registers[register].iter().copied().collect())
                .or_default()
                .push(index);
        }

        graph.step(
            WitnessOutput::Return {
                words: self.outputs.len(),
            },
            words(&registers, self.outputs.iter().copied()),
        );
        graph.step(
            WitnessOutput::CommittedFrame {
                words: self.columns.len().max(1),
            },
            self.columns
                .iter()
                .flat_map(|&column| registers[column].iter().copied())
                .chain(previous_reply)
                .collect(),
        );
        graph.group_images(self, &registers);
        graph.group_scheduled_outputs(self, &registers, scheduled_requests);
        graph.compute_groups = computations
            .into_iter()
            .map(|(preimage, instructions)| WitnessComputeGroup { preimage, instructions })
            .collect();
        graph.compute_groups.sort_by_key(|group| group.preimage.len());
        graph
    }
}
