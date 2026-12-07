use rcs::dsl2::scheduler::{ScheduleError, Scheduler};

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
    let (mut xa, mut xb) = (scheduler.hint(), scheduler.hint());
    let (mut a_x, mut b_x) = (scheduler.hint(), scheduler.hint());
    let (mut a_y, mut b_y) = (scheduler.hint(), scheduler.hint());

    scheduler
        .schedule(&[xa.dependency(), xb.dependency()], vec![Job::AX, Job::BX])
        .unwrap();
    scheduler
        .schedule(&[a_x.dependency(), a_y.dependency()], vec![Job::FinishA])
        .unwrap();
    scheduler
        .schedule(&[b_x.dependency(), b_y.dependency()], vec![Job::FinishB])
        .unwrap();

    scheduler.publish(&mut xa, 3u64).unwrap();
    assert_eq!(scheduler.pop_ready(), None);
    scheduler.publish(&mut xb, 5u64).unwrap();

    assert_eq!(scheduler.pop_ready(), Some(Job::AX));
    let x = xa.value().unwrap() + xb.value().unwrap();
    scheduler.publish(&mut a_x, x).unwrap();
    assert_eq!(scheduler.pop_ready(), Some(Job::BX));
    let x = xa.value().unwrap() * xb.value().unwrap();
    scheduler.publish(&mut b_x, x).unwrap();

    assert_eq!(scheduler.pop_ready(), None);
    assert_eq!(scheduler.pending_groups(), 2);

    scheduler.publish(&mut a_y, Lookahead(*b_x.value().unwrap())).unwrap();
    assert_eq!(scheduler.pop_ready(), Some(Job::FinishA));
    let a_frame = [*a_x.value().unwrap(), a_y.value().unwrap().0];
    assert_eq!(a_frame, [8, 15]);
    assert_eq!(scheduler.pop_ready(), None);
    assert_eq!(scheduler.pending_groups(), 1);

    scheduler.publish(&mut b_y, Lookahead(a_frame[0])).unwrap();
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
    let mut x = scheduler.hint();
    let mut y = scheduler.hint();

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
    assert_eq!(other.publish(&mut x, 1u8), Err(ScheduleError::ForeignHint));

    scheduler.publish(&mut x, 3).unwrap();
    assert_eq!(scheduler.pop_ready(), Some(Job::AX));
    assert_eq!(scheduler.publish(&mut x, 4), Err(ScheduleError::AlreadyPublished));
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

    scheduler.publish(&mut y, true).unwrap();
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
    let mut inputs: Vec<_> = signature.inputs.iter().map(|_| scheduler.hint()).collect();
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
            scheduler.publish(&mut inputs[input.id.0], ()).unwrap();
        }
    }

    let mut seen = vec![false; signature.steps.len()];
    while let Some(id) = scheduler.pop_ready() {
        let step = &signature.steps[id];
        assert!(step.preimage.iter().all(|id| inputs[id.0].value().is_some()));
        match step.output {
            WitnessOutput::Advice { reply, .. } | WitnessOutput::Call { reply, .. } => {
                scheduler.publish(&mut inputs[reply.0], ()).unwrap();
            }
            WitnessOutput::Return { .. } | WitnessOutput::CommittedFrame { .. } => {}
        }
        assert!(!std::mem::replace(&mut seen[id], true));
    }
    assert_eq!(scheduler.pending_groups(), 0);
    assert!(seen.into_iter().all(|step| step));

    let mut whole_kernel = Scheduler::default();
    let mut address = whole_kernel.hint();
    let groups = signature.groups.iter().filter(|group| group.completes_frame());
    for group in groups {
        assert_eq!(group.preimage, [signature.inputs[0].id]);
        whole_kernel.schedule(&[address.dependency()], vec![group]).unwrap();
    }
    assert_eq!(whole_kernel.pending_groups(), 1);
    assert!(whole_kernel.pop_ready().is_none());
    whole_kernel.publish(&mut address, 0u64).unwrap();
    assert!(whole_kernel.pop_ready().unwrap().completes_frame());
    assert!(whole_kernel.pop_ready().is_none());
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
