use rcs::dsl::scheduler::{ScheduleError, Scheduler};

#[derive(Debug, PartialEq, Eq)]
enum Job {
    AX,
    BX,
    FinishA,
    FinishB,
}

struct Lookahead(u64);

#[test]
fn publishes_early_outputs_while_components_wait_to_finish() {
    let mut scheduler = Scheduler::default();
    let (xa, xb) = (scheduler.hint(), scheduler.hint());
    let (a_x, b_x) = (scheduler.hint(), scheduler.hint());
    let (a_y, b_y) = (scheduler.hint(), scheduler.hint());

    scheduler
        .schedule(&[xa.dependency(), xb.dependency()], vec![Job::AX, Job::BX])
        .unwrap();
    scheduler
        .schedule(&[a_x.dependency(), a_y.dependency()], vec![Job::FinishA])
        .unwrap();
    scheduler
        .schedule(&[b_x.dependency(), b_y.dependency()], vec![Job::FinishB])
        .unwrap();

    scheduler.publish(&xa, 3u64).unwrap();
    assert_eq!(scheduler.pop_ready(), None);
    scheduler.publish(&xb, 5u64).unwrap();

    assert_eq!(scheduler.pop_ready(), Some(Job::AX));
    let x = xa.value().unwrap() + xb.value().unwrap();
    scheduler.publish(&a_x, x).unwrap();
    assert_eq!(scheduler.pop_ready(), Some(Job::BX));
    let x = xa.value().unwrap() * xb.value().unwrap();
    scheduler.publish(&b_x, x).unwrap();

    assert_eq!(scheduler.pop_ready(), None);
    assert_eq!(scheduler.pending_groups(), 2);

    scheduler.publish(&a_y, Lookahead(*b_x.value().unwrap())).unwrap();
    assert_eq!(scheduler.pop_ready(), Some(Job::FinishA));
    let a_frame = [*a_x.value().unwrap(), a_y.value().unwrap().0];
    assert_eq!(a_frame, [8, 15]);
    assert_eq!(scheduler.pop_ready(), None);
    assert_eq!(scheduler.pending_groups(), 1);

    scheduler.publish(&b_y, Lookahead(a_frame[0])).unwrap();
    assert_eq!(scheduler.pop_ready(), Some(Job::FinishB));
    let b_frame = [*b_x.value().unwrap(), b_y.value().unwrap().0];
    assert_eq!(b_frame, [15, 8]);
    assert_eq!(scheduler.pop_ready(), None);
    assert_eq!(scheduler.pending_groups(), 0);
}

#[test]
fn handles_fanout_duplicate_dependencies_and_late_registration() {
    let mut scheduler = Scheduler::default();
    let mut other = Scheduler::<Job>::default();
    let x = scheduler.hint();
    let y = scheduler.hint();

    scheduler
        .schedule(&[x.dependency(), x.dependency()], vec![Job::AX])
        .unwrap();
    scheduler
        .schedule(&[x.dependency(), y.dependency()], vec![Job::BX])
        .unwrap();

    assert_eq!(
        other.schedule(&[x.dependency()], vec![Job::AX]),
        Err(ScheduleError::ForeignHint)
    );
    assert_eq!(other.publish(&x, 1u8), Err(ScheduleError::ForeignHint));

    scheduler.publish(&x, 3).unwrap();
    assert_eq!(scheduler.pop_ready(), Some(Job::AX));
    assert_eq!(scheduler.publish(&x, 4), Err(ScheduleError::AlreadyPublished));
    assert_eq!(x.value(), Some(&3));
    assert_eq!(scheduler.pop_ready(), None);

    // The first group slot can now be reused. Only y still needs to arrive.
    scheduler
        .schedule(&[x.dependency(), y.dependency()], vec![Job::FinishA])
        .unwrap();
    scheduler
        .schedule(&[x.dependency()], vec![Job::FinishB])
        .unwrap();
    assert_eq!(scheduler.pop_ready(), Some(Job::FinishB));
    assert_eq!(scheduler.pending_groups(), 2);

    scheduler.publish(&y, true).unwrap();
    assert_eq!(scheduler.pop_ready(), Some(Job::BX));
    assert_eq!(scheduler.pop_ready(), Some(Job::FinishA));
    assert_eq!(scheduler.pop_ready(), None);
    assert_eq!(scheduler.pending_groups(), 0);
}

#[test]
fn xmss_signature_graph_registers_with_the_scheduler() {
    use rcs::dsl::{InputKind, WitnessOutput};
    use rcs::programs::xmss_legacy::dsl::XmssProgram;

    let model = XmssProgram::new().unwrap();
    let signature = (0..model.program.source.components.len() as u32)
        .filter_map(|id| model.program.kernel(id).ok())
        .map(|kernel| kernel.witness_graph())
        .find(|graph| {
            graph.steps.iter().any(|step| {
                matches!(step.output, WitnessOutput::Advice { site: "leaf index", .. })
            })
        })
        .expect("XMSS signature kernel");
    let mut scheduler = Scheduler::default();
    let inputs: Vec<_> = signature.inputs.iter().map(|_| scheduler.hint()).collect();
    for step in &signature.steps {
        let preimage: Vec<_> = step
            .preimage
            .iter()
            .map(|id| inputs[id.0].dependency())
            .collect();
        scheduler.schedule(&preimage, vec![step.id]).unwrap();
    }

    for input in &signature.inputs {
        if input.kind == InputKind::Arguments {
            scheduler.publish(&inputs[input.id.0], ()).unwrap();
        }
    }

    let mut seen = vec![false; signature.steps.len()];
    while let Some(id) = scheduler.pop_ready() {
        let step = &signature.steps[id];
        assert!(step.preimage.iter().all(|id| inputs[id.0].value().is_some()));
        match step.output {
            WitnessOutput::Advice { reply, .. } | WitnessOutput::Call { reply, .. } => {
                scheduler.publish(&inputs[reply.0], ()).unwrap();
            }
            WitnessOutput::Return { .. } | WitnessOutput::CommittedFrame { .. } => {}
        }
        assert!(!std::mem::replace(&mut seen[id], true));
    }
    assert_eq!(scheduler.pending_groups(), 0);
    assert!(seen.into_iter().all(|step| step));

    let mut whole_kernel = Scheduler::default();
    let address = whole_kernel.hint();
    let groups = signature.groups.iter().filter(|group| group.completes_frame());
    for group in groups {
        assert_eq!(group.preimage, [signature.inputs[0].id]);
        whole_kernel.schedule(&[address.dependency()], vec![group]).unwrap();
    }
    assert_eq!(whole_kernel.pending_groups(), 1);
    assert!(whole_kernel.pop_ready().is_none());
    whole_kernel.publish(&address, 0u64).unwrap();
    assert!(whole_kernel.pop_ready().unwrap().completes_frame());
    assert!(whole_kernel.pop_ready().is_none());
}

#[test]
fn xmss_bundle_links_inside_a_larger_registry() {
    use rcs::dsl::typed::{Component, ComponentBuilder, Config, component};
    use rcs::programs::xmss_1_layer::{COMPONENTS, ENTRY};

    #[component(inputs = 0)]
    fn extra<'scope>(b: &mut impl ComponentBuilder<'scope, 64, Config>) {
        b.receive(&[]);
    }

    assert_eq!(extra::ID, <extra as Component<64, Config>>::ID);
    rcs::component_registry!(REGISTRY: [extra, ...COMPONENTS]);
    let registry = REGISTRY;
    assert_eq!(registry.names::<21>()[8], "extra");
    assert_eq!(registry.names::<21>()[9], "wots_root");
    let program = registry.target(ENTRY).compile(true, vec![]).unwrap();
    assert_eq!(program.source.components.len(), 21);
}

#[test]
fn groups_images_by_their_exact_preimage() {
    use rcs::dsl::{Builder, WitnessGroup, WitnessImage, Word};

    let builder = Builder::new(1);
    let input = builder.input(0);
    let component = builder
        .finish(&[Word::constant(9), input, input, Word::constant(17)])
        .compile(0, &[])
        .unwrap();
    let graph = component.kernel.witness_graph();

    assert_eq!(
        graph.groups,
        [
            WitnessGroup {
                preimage: vec![],
                images: vec![WitnessImage::ReturnedWord(0), WitnessImage::ReturnedWord(3)],
            },
            WitnessGroup {
                preimage: vec![graph.inputs[0].id],
                images: vec![
                    WitnessImage::ReturnedWord(1),
                    WitnessImage::ReturnedWord(2),
                    WitnessImage::CommittedWord(0),
                    WitnessImage::Frame,
                ],
            },
        ],
    );
}

#[test]
fn spawned_component_returns_a_hint_before_its_frame_is_ready() {
    use rcs::dsl::scheduler::{Hint, WitnessComponent};

    struct Child;

    enum CallJob {
        Spawn(Hint<u64>, Hint<bool>, Hint<u64>),
        Return(Hint<u64>, Hint<u64>),
        Frame(Hint<bool>),
        Resume(Hint<u64>),
    }

    impl WitnessComponent<CallJob> for Child {
        type Inputs = (Hint<u64>, Hint<bool>);
        type Output = u64;

        fn register(
            self,
            scheduler: &mut Scheduler<CallJob>,
            (argument, finish): Self::Inputs,
            output: Hint<u64>,
        ) -> Result<(), ScheduleError> {
            scheduler.schedule(
                &[argument.dependency()],
                vec![CallJob::Return(argument.clone(), output)],
            )?;
            scheduler.schedule(&[finish.dependency()], vec![CallJob::Frame(finish.clone())])
        }
    }

    let mut scheduler = Scheduler::default();
    let argument = scheduler.hint();
    let finish = scheduler.hint();
    let reply = scheduler.hint();
    let reply_dependency = reply.dependency();

    scheduler
        .schedule(&[reply_dependency], vec![CallJob::Resume(reply.clone())])
        .unwrap();
    scheduler
        .schedule(
            &[argument.dependency()],
            vec![CallJob::Spawn(argument.clone(), finish.clone(), reply.clone())],
        )
        .unwrap();
    assert!(scheduler.pop_ready().is_none());

    scheduler.publish(&argument, 20).unwrap();
    let Some(CallJob::Spawn(argument, finish_input, destination)) = scheduler.pop_ready() else {
        panic!("expected ready call");
    };
    scheduler.spawn_into(Child, (argument, finish_input), &destination).unwrap();

    let Some(CallJob::Return(argument, output)) = scheduler.pop_ready() else {
        panic!("expected child return");
    };
    scheduler.publish(&output, argument.value().unwrap() * 2).unwrap();

    let Some(CallJob::Resume(result)) = scheduler.pop_ready() else {
        panic!("expected caller to resume");
    };
    assert_eq!(result.value(), Some(&40));
    assert_eq!(scheduler.publish(&reply, 41), Err(ScheduleError::AlreadyPublished));
    assert_eq!(scheduler.pending_groups(), 1);
    assert!(scheduler.pop_ready().is_none());

    // A dependency borrowed before publication also works for a late waiter.
    scheduler
        .schedule(&[reply_dependency], vec![CallJob::Resume(reply.clone())])
        .unwrap();
    assert!(matches!(scheduler.pop_ready(), Some(CallJob::Resume(_))));

    scheduler.publish(&finish, true).unwrap();
    let Some(CallJob::Frame(finish)) = scheduler.pop_ready() else {
        panic!("expected frame job");
    };
    assert_eq!(finish.value(), Some(&true));
    assert_eq!(scheduler.pending_groups(), 0);
}

#[test]
fn zero_witness_entrypoint_feeds_a_hint_to_a_compiled_circuit() {
    use rcs::dsl::scheduler::{Hint, WitnessComponent};
    use zoltraak_witness::{NativeError, NativeHost, xmss_legacy::witness_chain_3};

    enum Job {
        ReadOpening([u64; 2], Hint<[u64; 2]>),
        Circuit(Hint<[u64; 2]>, Hint<[u64; 2]>),
    }

    struct Entry;
    struct Opening;
    struct Circuit;

    impl WitnessComponent<Job> for Entry {
        type Inputs = [u64; 2];
        type Output = [u64; 2];

        fn register(
            self,
            scheduler: &mut Scheduler<Job>,
            proof_words: Self::Inputs,
            output: Hint<Self::Output>,
        ) -> Result<(), ScheduleError> {
            let opening = scheduler.spawn(Opening, proof_words)?;
            scheduler.spawn_into(Circuit, opening, &output)
        }
    }

    impl WitnessComponent<Job> for Opening {
        type Inputs = [u64; 2];
        type Output = [u64; 2];

        fn register(
            self,
            scheduler: &mut Scheduler<Job>,
            proof_words: Self::Inputs,
            output: Hint<Self::Output>,
        ) -> Result<(), ScheduleError> {
            scheduler.schedule(&[], vec![Job::ReadOpening(proof_words, output)])
        }
    }

    impl WitnessComponent<Job> for Circuit {
        type Inputs = Hint<[u64; 2]>;
        type Output = [u64; 2];

        fn register(
            self,
            scheduler: &mut Scheduler<Job>,
            opening: Self::Inputs,
            output: Hint<Self::Output>,
        ) -> Result<(), ScheduleError> {
            scheduler.schedule(
                &[opening.dependency()],
                vec![Job::Circuit(opening.clone(), output)],
            )
        }
    }

    #[derive(Default)]
    struct Frames(Vec<(u32, Vec<u64>)>);

    impl NativeHost for Frames {
        type Error = NativeError;

        fn advice(
            &mut self, _: u32, _: &'static str, _: &[u64], _: &mut [u64],
        ) -> Result<(), NativeError> {
            panic!("unexpected advice request")
        }

        fn external(
            &mut self, _: u32, _: u32, _: &[u64], _: &mut [u64],
        ) -> Result<(), NativeError> {
            panic!("unexpected external call")
        }

        fn push_frame(&mut self, component: u32, frame: Vec<u64>) {
            self.0.push((component, frame));
        }
    }

    let mut scheduler = Scheduler::default();
    let result = scheduler.spawn(Entry, [23, 42]).unwrap();
    let mut frames = Frames::default();
    assert_eq!(scheduler.pending_groups(), 1);
    assert!(result.value().is_none());

    while let Some(job) = scheduler.pop_ready() {
        match job {
            Job::ReadOpening(words, output) => scheduler.publish(&output, words).unwrap(),
            Job::Circuit(opening, output) => {
                let &[lo, hi] = opening.value().unwrap();
                let words = witness_chain_3(&mut frames, [1, 2, 3, lo, hi]).unwrap();
                scheduler.publish(&output, words).unwrap();
            }
        }
    }

    assert_eq!(result.value(), Some(&[23, 42]));
    assert_eq!(frames.0, [(7, vec![1, 2, 3, 23, 42])]);
    assert_eq!(scheduler.pending_groups(), 0);
}

#[test]
fn schedules_shared_computation_once_across_distinct_output_preimages() {
    use rcs::dsl::{Builder, WitnessComputeGroup, WitnessImage, Word};

    let mut builder = Builder::new(0);
    let a = builder.advice("a", &[], 1)[0];
    let b = builder.advice("b", &[], 1)[0];
    let c = builder.advice("c", &[], 1)[0];
    let shared = builder.rotate_left(b, 1);
    let left = builder.and(a, shared);
    let right = builder.and(shared, c);
    let component = builder.finish(&[left, shared, right, Word::constant(1)])
        .compile(0, &[])
        .unwrap();
    let source = component.kernel.rust_cached_witness().unwrap();
    assert_eq!(source.matches(".rotate_left(1)").count(), 1);
    let graph = component.kernel.witness_graph();
    let [a, b, c] = std::array::from_fn(|index| graph.inputs[index].id);
    assert_eq!(
        graph.compute_groups,
        [
            WitnessComputeGroup { preimage: vec![b], instructions: vec![3] },
            WitnessComputeGroup { preimage: vec![a, b], instructions: vec![4] },
            WitnessComputeGroup { preimage: vec![b, c], instructions: vec![5] },
        ],
    );
    for (index, inputs) in [vec![a, b], vec![b], vec![b, c]].into_iter().enumerate() {
        assert!(graph.output_groups.iter().any(|group| {
            group.preimage == inputs && group.images.contains(&WitnessImage::ReturnedWord(index))
        }));
    }
}
