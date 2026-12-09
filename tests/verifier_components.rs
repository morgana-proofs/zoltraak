//! Component programs run against both the native and extracted backends.
use rcs::{
    Digest, E, Result,
    transcript::ProofTranscript,
    verifier::component::{Args, Backend, Buffer, ComponentProgram, Frame, Layout, extract, run},
};
use serde::Serialize;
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
        };
        let result = Layout {
            fields: 1,
            indices: 0,
            buffers: 1,
            transcripts: 0,
        };
        match name {
            Block::Start => (
                Layout {
                    fields: 3, // initial claim and both halves of the public digest
                    indices: 1,
                    buffers: 0,
                    transcripts: 0,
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
    ) -> Result<Args<B>> {
        match name {
            Block::Start => {
                let proof = b.index(0);
                a.transcripts
                    .push(b.spawn_transcript(proof, [a.fields[1], a.fields[2]])?);
                a.fields.truncate(1);
                a.buffers.push(b.alloc(a.indices[0])?);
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
                b.store(&mut a.buffers[0], a.indices[1], r)?;
                Ok(a)
            }
            Block::Step => {
                let mut a = b.call(Block::ReadRound.into(), a)?;
                let r = b.load(&mut a.buffers[0], a.indices[1])?;
                // ReadRound returns the three coefficients in increasing degree.
                let qr = b.mul(a.fields[2], r);
                let slope = b.add(a.fields[1], qr);
                let sr = b.mul(slope, r);
                a.fields[0] = b.add(a.fields[0], sr);
                a.fields.truncate(1);
                let one = b.index(1);
                a.indices[1] = b.index_add(a.indices[1], one)?;
                b.call(Block::Test.into(), a)
            }
            Block::Done => {
                b.finish_transcript(a.transcripts.pop().unwrap())?;
                a.indices.clear();
                Ok(a)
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
        let mut proof: Vec<u8> = (0..32 * count).map(|i| i as u8).collect();
        let inputs = || Frame {
            fields: vec![claim, lo, hi],
            indices: vec![count],
            buffers: vec![],
            transcripts: vec![],
        };
        let mut reference = ProofTranscript::new(&proof, domain, public, true);
        let (point, value) =
            leanvm_verifier::transcript::sumcheck(&mut reference, claim, 3, &vec![None; count])?;
        let (mut result, reads) = run(&Sumcheck, inputs(), &[&proof])?;
        assert_eq!(reads, [reference.finish()?]);
        assert_eq!(result.fields, [value]);
        for (i, x) in point.into_iter().enumerate() {
            assert_eq!(result.buffers[0].load(i)?, x);
        }
        assert!(result.buffers[0].load(count).is_err());
        if count > 0 {
            assert!(run(&Sumcheck, inputs(), &[&proof[..proof.len() - 1]]).is_err());
        }
        proof.push(0);
        assert!(run(&Sumcheck, inputs(), &[&proof]).is_err());
    }
    Ok(())
}

#[test]
fn extraction_keeps_selected_calls_and_returns_the_successor_handles() -> Result<()> {
    let graph = extract(&Sumcheck)?;
    assert_eq!(graph.program_id, Digest([17; 32]).words());
    assert_eq!(graph.entry, Block::Start);
    assert_eq!(graph.components.len(), 5);
    let block = |name| graph.components.iter().find(|b| b.name == name).unwrap();
    let test = serde_json::to_value(block(Block::Test))?;
    let start = serde_json::to_value(block(Block::Start))?;
    let frame = |fields, indices, buffers, transcripts| {
        json!({
            "fields": fields, "indices": indices, "buffers": buffers, "transcripts": transcripts
        })
    };
    let active = frame(vec![0], vec![1, 2], vec![3], vec![4]);
    let initial = frame(vec![0], vec![3, 7], vec![6], vec![5]);
    assert_eq!(
        start["instructions"],
        json!([{"Index":0},{"SpawnTranscript":[4,[1,2]]},{"Alloc":3},{"Index":0},
               {"Call":[{"Fixed":"Test"},initial]}])
    );
    assert_eq!(start["results"], frame(vec![8], vec![], vec![9], vec![]));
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
fn buffer_reads_are_bounded_and_observe_the_last_store() -> Result<()> {
    let mut buffer = Buffer::alloc(1)?;
    assert!(buffer.load(0).is_err());
    assert!(buffer.store(1, E::ONE).is_err());
    buffer.store(0, E::ONE)?;
    buffer.store(0, E::ZERO)?;
    assert_eq!(buffer.load(0)?, E::ZERO);
    Ok(())
}

#[derive(Copy, Clone, PartialEq, Eq, Hash, Serialize)]
enum Dispatch {
    SelectedCall,
    BadCallInput,
    BadCallOutput,
    Read,
    ReturnsField,
    IgnoredCheck,
    AbandonTranscript,
    IgnoredFinish,
    UntakenBadCall,
    NeedsField,
    Done,
}

fn open_test_proof<B: Backend>(b: &mut B) -> Result<B::Transcript> {
    let proof = b.index(0);
    let zero = b.literal(E::ZERO);
    b.spawn_transcript(proof, [zero; 2])
}

fn read_test_proof<B: Backend>(b: &mut B) -> Result<()> {
    let mut t = open_test_proof(b)?;
    b.read_scalar(&mut t)?;
    b.finish_transcript(t)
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
    ) -> Result<Args<B>> {
        match name {
            Self::SelectedCall | Self::BadCallInput | Self::BadCallOutput => {
                let mode = args.indices.remove(0);
                let one = b.index(1);
                let read = b.less(mode, one);
                let callee = b.select_name(read, Self::Read.into(), Self::Done.into());
                let fallback = match name {
                    Self::BadCallInput => Self::NeedsField,
                    Self::BadCallOutput => Self::ReturnsField,
                    _ => Self::IgnoredCheck,
                };
                let other = b.less(one, mode);
                let callee = b.select_name(other, fallback.into(), callee);
                args = b.call(callee, args)?;
                args = b.call(callee, args)?;
                read_test_proof(b)?;
            }
            Self::Read => {
                read_test_proof(b)?;
            }
            Self::AbandonTranscript => {
                let _ = open_test_proof(b)?;
            }
            Self::IgnoredFinish => {
                let transcript = open_test_proof(b)?;
                let _ = b.finish_transcript(transcript);
            }
            Self::ReturnsField => args.fields.push(b.literal(E::ONE)),
            Self::UntakenBadCall => {
                let zero = b.index(0);
                let condition = b.less(zero, zero);
                let callee = b.select_name(condition, Self::NeedsField.into(), Self::Done.into());
                return b.call(callee, args);
            }
            Self::IgnoredCheck => {
                let zero = b.literal(E::ZERO);
                let one = b.literal(E::ONE);
                let _ = b.check_equal(zero, one);
            }
            Self::NeedsField | Self::Done => args.fields.clear(),
        };
        Ok(args)
    }
}

#[test]
fn dropped_failure_rejects_and_both_call_signatures_are_checked() {
    let args = || Frame {
        fields: vec![],
        indices: vec![],
        buffers: vec![],
        transcripts: vec![],
    };
    assert!(run(&Dispatch::IgnoredCheck, args(), &[]).is_err());
    assert!(run(&Dispatch::UntakenBadCall, args(), &[]).is_ok());
    assert!(extract(&Dispatch::UntakenBadCall).is_err());
    assert!(matches!(
        extract(&Dispatch::AbandonTranscript),
        Err(rcs::Error::Reduction("component unfinished transcript"))
    ));
    assert!(matches!(
        run(&Dispatch::AbandonTranscript, args(), &[&[]]),
        Err(rcs::Error::Reduction("component unfinished transcript"))
    ));
    assert!(run(&Dispatch::IgnoredFinish, args(), &[&[1]]).is_err());
}

#[test]
fn selected_names_compose_and_can_be_called_twice() -> Result<()> {
    let input = |mode| Frame {
        fields: vec![],
        indices: vec![mode],
        buffers: vec![],
        transcripts: vec![],
    };
    for (mode, reads) in [(0, 3), (1, 1)] {
        let (_, logs) = run(&Dispatch::SelectedCall, input(mode), &[&[0; 16]])?;
        assert_eq!(logs.len(), reads);
        assert!(logs.iter().all(|r| r.scalars == [E::ZERO]));
    }
    assert!(run(&Dispatch::SelectedCall, input(2), &[&[0; 16]]).is_err());

    let graph = extract(&Dispatch::SelectedCall)?;
    assert_eq!(graph.components.len(), 4);
    let ops = serde_json::to_value(&graph.components[0].instructions)?;
    assert_eq!(
        ops[2],
        json!({"SelectName":[2,{"Fixed":"Read"},{"Fixed":"Done"}]})
    );
    assert_eq!(
        ops[4],
        json!({"SelectName":[4,{"Fixed":"IgnoredCheck"},{"Selected":3}]})
    );
    assert_eq!(ops[5]["Call"][0], json!({"Selected":5}));
    assert_eq!(ops[6]["Call"][0], ops[5]["Call"][0]);
    for bad in [Dispatch::BadCallInput, Dispatch::BadCallOutput] {
        assert!(matches!(
            extract(&bad),
            Err(rcs::Error::Reduction("component call signature"))
        ));
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Serialize)]
enum Nested {
    Parent,
    Child,
}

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
        };
        match name {
            Self::Parent => (
                Layout {
                    fields: 2,
                    indices: 2,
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
    ) -> Result<Args<B>> {
        match name {
            Self::Parent => {
                let mut parent = b.spawn_transcript(a.indices[0], [a.fields[0], a.fields[1]])?;
                let first = b.read_scalar(&mut parent)?;
                let challenge = b.sample(&mut parent);
                let child = b.spawn_transcript(a.indices[1], [first, challenge])?;
                a.indices.clear();
                a.fields.clear();
                a.transcripts.push(child);
                let mut a = b.call(Self::Child.into(), a)?;
                let mut child = a.transcripts.pop().unwrap();
                b.read_scalar(&mut parent)?;
                let parent_end = b.sample(&mut parent);
                let child_end = b.sample(&mut child);
                b.finish_transcript(child)?;
                b.finish_transcript(parent)?;
                a.fields.extend([challenge, parent_end, child_end]);
                Ok(a)
            }
            Self::Child => {
                let child = &mut a.transcripts[0];
                a.fields.push(b.read_scalar(child)?);
                let bits = b.index(0);
                b.grind(child, bits)?;
                a.fields.push(b.sample(child));
                Ok(a)
            }
        }
    }
}

#[test]
fn independent_transcripts_match_pinned_replays_across_a_call() -> Result<()> {
    let program = Nested::Parent;
    let public = Digest(std::array::from_fn(|i| i as u8));
    let (lo, hi) = public.halves();
    let inputs = || Frame {
        fields: vec![lo, hi],
        indices: vec![1, 0],
        buffers: vec![],
        transcripts: vec![],
    };
    let parent_bytes: [u8; 32] = std::array::from_fn(|i| 31 - i as u8);
    let child_bytes = [0x5a; 16];
    let mut parent = ProofTranscript::new(&parent_bytes, program.program_id(), public, true);
    let first = parent.next_scalar()?;
    let challenge = parent.sample();
    parent.next_scalar()?;
    let parent_end = parent.sample();
    let child_digest = Digest::from_halves(first, challenge);
    let mut child = ProofTranscript::new(&child_bytes, program.program_id(), child_digest, true);
    let value = child.next_scalar()?;
    child.grind_check(0)?;
    let child_challenge = child.sample();
    let child_end = child.sample();

    let (result, logs) = run(&program, inputs(), &[&child_bytes, &parent_bytes])?;
    assert_eq!(
        result.fields,
        [value, child_challenge, challenge, parent_end, child_end]
    );
    assert_eq!(logs, [parent.finish()?, child.finish()?]);

    assert!(run(&program, inputs(), &[&child_bytes[..15], &parent_bytes]).is_err());
    assert!(run(&program, inputs(), &[&[0x5a; 17], &parent_bytes]).is_err());
    assert!(run(&program, inputs(), &[&child_bytes]).is_err());
    assert!(run(&program, inputs(), &[&child_bytes, &parent_bytes, &[]]).is_err());

    let graph = extract(&program)?;
    let ops = serde_json::to_value(&graph.components[0].instructions)?;
    assert_eq!(ops[3], json!({"SpawnTranscript":[3,[6,8]]})); // child digest comes from parent
    assert_eq!(ops[4]["Call"][1]["transcripts"], json!([9])); // transfer only the child
    assert_eq!(ops[5], json!({"ReadScalar":7})); // resume the saved parent
    assert_eq!(ops[7], json!({"Sample":12})); // resume the returned child
    assert_eq!(ops[8], json!({"FinishTranscript":17}));
    assert_eq!(ops[9], json!({"FinishTranscript":15}));
    Ok(())
}
