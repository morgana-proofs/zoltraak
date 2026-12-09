//! Component programs run against both the native and extracted backends.
use rcs::{
    Digest, E, Result,
    transcript::ProofTranscript,
    verifier::component::{Args, Backend, Buffer, ComponentProgram, Frame, Layout, Verification, extract, run},
};
use serde::Serialize;
use std::{ops::ControlFlow::Continue, panic::catch_unwind};
use serde_json::json;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
enum Block {
    Start,
    Test,
    Step,
    ReadRound,
    Done,
}

struct Sumcheck;

impl ComponentProgram for Sumcheck {
    type Label = Block;
    fn program_id(&self) -> Digest {
        Digest([17; 32])
    }
    fn entry(&self) -> Block {
        Block::Start
    }
    fn signature(&self, name: Block) -> (Layout, Layout) {
        let active = Layout {
            fields: 1,
            indices: 2,
            buffers: 1,
            transcripts: 1,
            proofs: 0,
        };
        let result = Layout {
            fields: 1,
            indices: 0,
            buffers: 1,
            transcripts: 0,
            proofs: 0,
        };
        match name {
            Block::Start => (
                Layout {
                    fields: 3, // initial claim and both halves of the public digest
                    indices: 1,
                    buffers: 0,
                    transcripts: 0,
                    proofs: 1,
                },
                result,
            ),
            Block::ReadRound => (
                active,
                Layout {
                    fields: 3,
                    ..active
                },
            ),
            Block::Test | Block::Step | Block::Done => (active, result),
        }
    }

    fn body<B: Backend<Label = Block>>(
        &self,
        name: Block,
        b: &mut B,
        mut a: Args<B>,
    ) -> Verification<Args<B>> {
        match name {
            Block::Start => {
                let proof = a.proofs.remove(0);
                let public_input = b.digest_from_halves(a.fields[1], a.fields[2]);
                a.transcripts.push(b.spawn_transcript(proof, self.program_id(), public_input));
                a.fields.truncate(1);
                a.buffers.push(b.alloc(a.indices[0]));
                a.indices.push(b.index(0));
                b.call(Block::Test.into(), a)
            }
            Block::Test => {
                let more = b.less(a.indices[1], a.indices[0]);
                let next = b.select_name(more, Block::Step.into(), Block::Done.into());
                b.call(next, a)
            }
            Block::ReadRound => {
                let t = &mut a.transcripts[0];
                a.fields = b.round_poly::<3>(t, a.fields[0], None)?.into();
                let r = b.sample(t);
                b.store(&mut a.buffers[0], a.indices[1], r);
                Continue(a)
            }
            Block::Step => {
                let mut a = b.call(Block::ReadRound.into(), a)?;
                let r = b.load(&mut a.buffers[0], a.indices[1]);
                // ReadRound returns the three coefficients in increasing degree.
                let qr = b.mul(a.fields[2], r);
                let slope = b.add(a.fields[1], qr);
                let sr = b.mul(slope, r);
                a.fields[0] = b.add(a.fields[0], sr);
                a.fields.truncate(1);
                let one = b.index(1);
                a.indices[1] = b.index_add(a.indices[1], one);
                b.call(Block::Test.into(), a)
            }
            Block::Done => {
                b.finish_transcript(&mut a.transcripts.pop().unwrap())?;
                a.indices.clear();
                Continue(a)
            }
        }
    }
}

#[test]
fn native_loop_agrees_with_pinned_sumcheck() -> Result<()> {
    let domain = Digest([17; 32]);
    let public = Digest([29; 32]);
    let (lo, hi) = public.halves();
    let claim = E::new(19, 23);
    for count in [0, 1, 5, 17] {
        let proof: Vec<u8> = (0..32 * count).map(|i| i as u8).collect();
        let inputs = |proof| Frame {
            fields: vec![claim, lo, hi],
            indices: vec![count],
            buffers: vec![],
            transcripts: vec![],
            proofs: vec![proof],
        };
        let mut reference = ProofTranscript::new(&proof, domain, public, true);
        let (point, value) =
            leanvm_verifier::transcript::sumcheck(&mut reference, claim, 3, &vec![None; count])?;
        let mut result = run(&Sumcheck, inputs(proof.as_slice())).continue_value().expect("valid proof");
        reference.finish()?;
        assert_eq!(result.fields, [value]);
        for (i, x) in point.into_iter().enumerate() {
            assert_eq!(result.buffers[0].load(i), x);
        }
        assert!(catch_unwind(move || result.buffers[0].load(count)).is_err());
        if count > 0 {
            assert!(run(&Sumcheck, inputs(&proof[..proof.len() - 1])).is_break());
        }
        let mut extended = proof.clone();
        extended.push(0);
        assert!(run(&Sumcheck, inputs(extended.as_slice())).is_break());
    }
    Ok(())
}

#[test]
fn extraction_keeps_selected_calls_and_returns_the_successor_handles() -> Result<()> {
    let graph = extract(&Sumcheck);
    assert_eq!(graph.program_id, Digest([17; 32]).words());
    assert_eq!(graph.entry, Block::Start);
    assert_eq!(graph.components.len(), 5);
    let block = |name| graph.components.iter().find(|b| b.name == name).unwrap();
    let test = serde_json::to_value(block(Block::Test))?;
    let start = serde_json::to_value(block(Block::Start))?;
    let frame = |fields, indices, buffers, transcripts| {
        json!({
            "fields": fields, "indices": indices, "buffers": buffers, "transcripts": transcripts,
            "proofs": []
        })
    };
    let active = frame(vec![0], vec![1, 2], vec![3], vec![4]);
    let initial = frame(vec![0], vec![3, 8], vec![7], vec![6]);
    let iv = Sumcheck.program_id().words();
    assert_eq!(
        start["instructions"],
        json!([{"DigestFromHalves":[1,2]},{"SpawnTranscript":[4,iv,5]},{"Alloc":3},{"Index":0},
               {"Call":[{"Fixed":"Test"},initial]}])
    );
    assert_eq!(start["results"], frame(vec![9], vec![], vec![10], vec![]));
    assert_eq!(
        test["instructions"],
        json!([{"Less":[2,1]},
        {"SelectName":[5,{"Fixed":"Step"},{"Fixed":"Done"}]},{"Call":[{"Selected":6},active]}])
    );
    assert_eq!(test["results"], frame(vec![7], vec![], vec![8], vec![]));
    let read = serde_json::to_value(block(Block::ReadRound))?;
    assert_eq!(
        read["instructions"],
        json!([{"RoundPoly":[4,3,0,null]},{"Sample":5},{"Store":[3,2,10]}])
    );
    assert_eq!(
        read["results"],
        frame(vec![6, 7, 8], vec![1, 2], vec![11], vec![9])
    );
    let step = serde_json::to_value(block(Block::Step))?;
    let next = frame(vec![17], vec![8, 19], vec![12], vec![11]);
    assert_eq!(
        step["instructions"],
        json!([{"Call":[{"Fixed":"ReadRound"},active]},{"Load":[10,9]},
               {"Mul":[7,13]},{"Add":[6,14]},{"Mul":[15,13]},{"Add":[5,16]},
               {"Index":1},{"IndexAdd":[9,18]},{"Call":[{"Fixed":"Test"},next]}])
    );
    assert_eq!(step["results"], frame(vec![20], vec![], vec![21], vec![]));
    let done = serde_json::to_value(block(Block::Done))?;
    assert_eq!(done["instructions"], json!([{"FinishTranscript":4}]));
    assert_eq!(done["results"], frame(vec![0], vec![], vec![3], vec![]));
    Ok(())
}

#[test]
fn buffer_reads_are_bounded_and_observe_the_last_store() {
    assert_must_not_happen(|| { Buffer::alloc(1).load(0); }, "uninitialized cell");
    assert_must_not_happen(|| { Buffer::alloc(1).load(1); }, "load index out of bounds");
    assert_must_not_happen(|| Buffer::alloc(1).store(1, E::ONE), "store index out of bounds");
    assert_must_not_happen(|| { Buffer::alloc(usize::MAX); }, "buffer capacity overflow");
    let mut buffer = Buffer::alloc(1);
    buffer.store(0, E::ONE);
    buffer.store(0, E::ZERO);
    assert_eq!(buffer.load(0), E::ZERO);
}

fn assert_must_not_happen(f: impl FnOnce() + std::panic::UnwindSafe, detail: &str) {
    let panic = catch_unwind(f).expect_err("expected verifier invariant panic");
    let message = panic.downcast_ref::<String>().expect("expected a panic message");
    assert!(message.contains("MustNotHappen"), "{message}");
    assert!(message.contains(detail), "{message}");
}

#[derive(Copy, Clone, PartialEq, Eq, Hash, Serialize)]
enum Dispatch {
    SelectedCall,
    BadCallInput,
    BadCallOutput,
    Read,
    ReturnsField,
    RejectCheck,
    IgnoredIndexOverflow,
    AbandonTranscript,
    RejectFinish,
    ReadAfterFinish,
    FinishTwice,
    UntakenBadCall,
    NeedsField,
    Done,
}

fn open_test_proof<B: Backend>(b: &mut B, proof: B::Proof) -> B::Transcript {
    let zero = b.literal(E::ZERO);
    let public_input = b.digest_from_halves(zero, zero);
    b.spawn_transcript(proof, Dispatch::Done.program_id(), public_input)
}

fn read_test_proof<B: Backend>(b: &mut B, proof: B::Proof) -> Verification<()> {
    let mut t = open_test_proof(b, proof);
    b.read_scalar(&mut t)?;
    b.finish_transcript(&mut t)
}

impl ComponentProgram for Dispatch {
    type Label = Self;
    fn program_id(&self) -> Digest {
        Digest([0; 32])
    }
    fn entry(&self) -> Self {
        *self
    }
    fn signature(&self, name: Self) -> (Layout, Layout) {
        let empty = Layout {
            fields: 0,
            indices: 0,
            buffers: 0,
            transcripts: 0,
            proofs: 1,
        };
        let one_field = Layout { fields: 1, ..empty };
        match name {
            Self::SelectedCall | Self::BadCallInput | Self::BadCallOutput => (
                Layout {
                    indices: 1,
                    ..empty
                },
                empty,
            ),
            Self::ReturnsField => (empty, one_field),
            Self::NeedsField => (one_field, empty),
            _ => (empty, empty),
        }
    }
    fn body<B: Backend<Label = Self>>(
        &self,
        name: Self,
        b: &mut B,
        mut args: Args<B>,
    ) -> Verification<Args<B>> {
        let proof = args.proofs[0];
        match name {
            Self::SelectedCall | Self::BadCallInput | Self::BadCallOutput => {
                let mode = args.indices.remove(0);
                let one = b.index(1);
                let read = b.less(mode, one);
                let callee = b.select_name(read, Self::Read.into(), Self::Done.into());
                let fallback = match name {
                    Self::BadCallInput => Self::NeedsField,
                    Self::BadCallOutput => Self::ReturnsField,
                    _ => Self::RejectCheck,
                };
                let other = b.less(one, mode);
                let callee = b.select_name(other, fallback.into(), callee);
                args = b.call(callee, args)?;
                args = b.call(callee, args)?;
                read_test_proof(b, proof)?;
            }
            Self::Read => {
                read_test_proof(b, proof)?;
            }
            Self::AbandonTranscript => {
                let _ = open_test_proof(b, proof);
            }
            Self::RejectFinish => {
                let mut transcript = open_test_proof(b, proof);
                b.finish_transcript(&mut transcript)?;
            }
            Self::ReadAfterFinish | Self::FinishTwice => {
                let mut transcript = open_test_proof(b, proof);
                b.finish_transcript(&mut transcript)?;
                if name == Self::ReadAfterFinish {
                    b.read_scalar(&mut transcript)?;
                } else {
                    b.finish_transcript(&mut transcript)?;
                }
            }
            Self::ReturnsField => args.fields.push(b.literal(E::ONE)),
            Self::UntakenBadCall => {
                let zero = b.index(0);
                let condition = b.less(zero, zero);
                let callee = b.select_name(condition, Self::NeedsField.into(), Self::Done.into());
                return b.call(callee, args);
            }
            Self::RejectCheck => {
                let zero = b.literal(E::ZERO);
                let one = b.literal(E::ONE);
                let equal = b.equal(zero, one);
                b.require(equal)?;
            }
            Self::IgnoredIndexOverflow => {
                let max = b.index(usize::MAX);
                let one = b.index(1);
                let _ = b.index_add(max, one);
            }
            Self::NeedsField | Self::Done => args.fields.clear(),
        };
        Continue(args)
    }
}

#[test]
fn explicit_rejection_and_invalid_component_programs() {
    let args = |proof| Frame {
        fields: vec![],
        indices: vec![],
        buffers: vec![],
        transcripts: vec![],
        proofs: vec![proof],
    };
    assert!(run(&Dispatch::RejectCheck, args(&[] as &[u8])).is_break());
    let graph = extract(&Dispatch::RejectCheck);
    let ops = serde_json::to_value(&graph.components[0].instructions).unwrap();
    assert_eq!(ops[2], json!({"Equal":[1,2]}));
    assert_eq!(ops[3], json!({"Require":3}));
    assert_must_not_happen(|| { let _ = run(&Dispatch::IgnoredIndexOverflow, args(&[] as &[u8])); }, "index overflow");
    assert!(run(&Dispatch::UntakenBadCall, args(&[] as &[u8])).is_continue());
    assert_must_not_happen(|| { extract(&Dispatch::UntakenBadCall); }, "component call signature");
    let graph = extract(&Dispatch::AbandonTranscript);
    assert_eq!(graph.components.len(), 1);
    assert!(run(&Dispatch::AbandonTranscript, args(&[] as &[u8])).is_continue());
    assert!(run(&Dispatch::RejectFinish, args(&[1])).is_break());
    for case in [Dispatch::ReadAfterFinish, Dispatch::FinishTwice] {
        assert_must_not_happen(|| { let _ = run(&case, args(&[] as &[u8])); }, "transcript already finished");
    }
}

#[test]
fn selected_names_compose_and_can_be_called_twice() -> Result<()> {
    let input = |mode| Frame {
        fields: vec![],
        indices: vec![mode],
        buffers: vec![],
        transcripts: vec![],
        proofs: vec![&[0u8; 16] as &[u8]],
    };
    for mode in [0, 1] {
        assert!(run(&Dispatch::SelectedCall, input(mode)).is_continue());
    }
    assert!(run(&Dispatch::SelectedCall, input(2)).is_break());

    let graph = extract(&Dispatch::SelectedCall);
    assert_eq!(graph.components.len(), 4);
    let ops = serde_json::to_value(&graph.components[0].instructions)?;
    assert_eq!(
        ops[2],
        json!({"SelectName":[3,{"Fixed":"Read"},{"Fixed":"Done"}]})
    );
    assert_eq!(
        ops[4],
        json!({"SelectName":[5,{"Fixed":"RejectCheck"},{"Selected":4}]})
    );
    assert_eq!(ops[5]["Call"][0], json!({"Selected":6}));
    assert_eq!(ops[6]["Call"][0], ops[5]["Call"][0]);
    for bad in [Dispatch::BadCallInput, Dispatch::BadCallOutput] {
        assert_must_not_happen(|| { extract(&bad); }, "component call signature");
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Serialize)]
enum Nested {
    Parent,
    Child,
}

const NESTED_CHILD_IV: Digest = Digest([0xa4; 32]);

impl ComponentProgram for Nested {
    type Label = Self;
    fn program_id(&self) -> Digest {
        Digest([0xa3; 32])
    }
    fn entry(&self) -> Self {
        Self::Parent
    }
    fn signature(&self, name: Self) -> (Layout, Layout) {
        let empty = Layout {
            fields: 0,
            indices: 0,
            buffers: 0,
            transcripts: 0,
            proofs: 0,
        };
        match name {
            Self::Parent => (
                Layout {
                    fields: 2,
                    proofs: 2,
                    ..empty
                },
                Layout { fields: 5, ..empty },
            ),
            Self::Child => (
                Layout {
                    transcripts: 1,
                    ..empty
                },
                Layout {
                    fields: 2,
                    transcripts: 1,
                    ..empty
                },
            ),
        }
    }
    fn body<B: Backend<Label = Self>>(
        &self,
        name: Self,
        b: &mut B,
        mut a: Args<B>,
    ) -> Verification<Args<B>> {
        match name {
            Self::Parent => {
                let parent_proof = a.proofs.remove(0);
                let public_input = b.digest_from_halves(a.fields[0], a.fields[1]);
                let mut parent = b.spawn_transcript(parent_proof, self.program_id(), public_input);
                let first = b.read_scalar(&mut parent)?;
                let challenge = b.sample(&mut parent);
                let child_proof = a.proofs.remove(0);
                let child_digest = b.digest_from_halves(first, challenge);
                let child = b.spawn_transcript(child_proof, NESTED_CHILD_IV, child_digest);
                a.indices.clear();
                a.fields.clear();
                a.transcripts.push(child);
                let mut a = b.call(Self::Child.into(), a)?;
                let mut child = a.transcripts.pop().unwrap();
                b.read_scalar(&mut parent)?;
                let parent_end = b.sample(&mut parent);
                let child_end = b.sample(&mut child);
                b.finish_transcript(&mut child)?;
                b.finish_transcript(&mut parent)?;
                a.fields.extend([challenge, parent_end, child_end]);
                Continue(a)
            }
            Self::Child => {
                let child = &mut a.transcripts[0];
                a.fields.push(b.read_scalar(child)?);
                let bits = b.index(0);
                b.grind(child, bits)?;
                a.fields.push(b.sample(child));
                Continue(a)
            }
        }
    }
}

#[test]
fn independent_transcripts_match_pinned_replays_across_a_call() -> Result<()> {
    let program = Nested::Parent;
    let public = Digest(std::array::from_fn(|i| i as u8));
    let (lo, hi) = public.halves();
    let inputs = |proofs| Frame {
        fields: vec![lo, hi],
        indices: vec![],
        buffers: vec![],
        transcripts: vec![],
        proofs,
    };
    let parent_bytes: [u8; 32] = std::array::from_fn(|i| 31 - i as u8);
    let child_bytes = [0x5a; 16];
    let mut parent = ProofTranscript::new(&parent_bytes, program.program_id(), public, true);
    let first = parent.next_scalar()?;
    let challenge = parent.sample();
    parent.next_scalar()?;
    let parent_end = parent.sample();
    let child_digest = Digest::from_halves(first, challenge);
    let mut child = ProofTranscript::new(&child_bytes, NESTED_CHILD_IV, child_digest, true);
    let value = child.next_scalar()?;
    child.grind_check(0)?;
    let child_challenge = child.sample();
    let child_end = child.sample();

    let result = run(&program, inputs(vec![parent_bytes.as_slice(), &child_bytes])).continue_value().expect("valid proof");
    assert_eq!(
        result.fields,
        [value, child_challenge, challenge, parent_end, child_end]
    );
    parent.finish()?;
    child.finish()?;

    assert!(run(&program, inputs(vec![parent_bytes.as_slice(), &child_bytes[..15]])).is_break());
    assert!(run(&program, inputs(vec![parent_bytes.as_slice(), &[0x5a; 17]])).is_break());
    assert_must_not_happen(|| { let _ = run(&program, inputs(vec![child_bytes.as_slice()])); }, "component call signature");

    let graph = extract(&program);
    let ops = serde_json::to_value(&graph.components[0].instructions)?;
    assert_eq!(ops[1], json!({"SpawnTranscript":[2,program.program_id().words(),4]}));
    assert_eq!(ops[4], json!({"DigestFromHalves":[7,9]}));
    assert_eq!(ops[5], json!({"SpawnTranscript":[3,NESTED_CHILD_IV.words(),10]}));
    assert_eq!(ops[6]["Call"][1]["transcripts"], json!([11])); // transfer only the child
    assert_eq!(ops[7], json!({"ReadScalar":8})); // resume the saved parent
    assert_eq!(ops[9], json!({"Sample":14})); // resume the returned child
    assert_eq!(ops[10], json!({"FinishTranscript":19}));
    assert_eq!(ops[11], json!({"FinishTranscript":17}));
    Ok(())
}
