use super::*;
use crate::dsl::scheduler::{Hint, ScheduleError, Scheduler, WitnessComponent};
use std::ops::Range;
use witness::Replay;

type Frames = Vec<Vec<Vec<u64>>>;

struct Prefixes<'a> {
    rows: u32,
    ranges: Vec<Range<usize>>,
    children: Vec<FoldChild>,
    replays: Vec<Replay<'a>>,
    segment_frames: Vec<(Frames, bool)>,
}

struct Folded<'a> {
    prefixes: Prefixes<'a>,
    fold: Option<Proof>,
    output: MatrixPair,
}

enum Job<'a> {
    // Whole phases preserve the existing parallel segment fan-out. The native
    // recursive kernels still service their internal requests synchronously.
    Prefixes(Inputs<'a>, Hint<Prefixes<'a>>),
    Fold(Hint<Prefixes<'a>>, Hint<Folded<'a>>),
    Execute(Hint<Folded<'a>>, Hint<PreparedChildren>),
}

struct Inputs<'a> {
    pairs: &'a [Claim],
    segments: &'a [Segment<'a>],
}

struct Entry;
struct PartialFold;
struct Aggregation;

impl<'a> WitnessComponent<Job<'a>> for Entry {
    type Inputs = Inputs<'a>;
    type Output = PreparedChildren;

    fn register(
        self,
        scheduler: &mut Scheduler<Job<'a>>,
        inputs: Self::Inputs,
        output: Hint<PreparedChildren>,
    ) -> std::result::Result<(), ScheduleError> {
        let prefixes = scheduler.hint();
        scheduler.schedule(&[], vec![Job::Prefixes(inputs, prefixes.clone())])?;
        let folded = scheduler.spawn(PartialFold, prefixes)?;
        scheduler.spawn_into(Aggregation, folded, &output)
    }
}

impl<'a> WitnessComponent<Job<'a>> for PartialFold {
    type Inputs = Hint<Prefixes<'a>>;
    type Output = Folded<'a>;

    fn register(
        self,
        scheduler: &mut Scheduler<Job<'a>>,
        prefixes: Self::Inputs,
        output: Hint<Self::Output>,
    ) -> std::result::Result<(), ScheduleError> {
        scheduler.schedule(
            &[prefixes.dependency()],
            vec![Job::Fold(prefixes.clone(), output)],
        )
    }
}

impl<'a> WitnessComponent<Job<'a>> for Aggregation {
    type Inputs = Hint<Folded<'a>>;
    type Output = PreparedChildren;

    fn register(
        self,
        scheduler: &mut Scheduler<Job<'a>>,
        folded: Self::Inputs,
        output: Hint<Self::Output>,
    ) -> std::result::Result<(), ScheduleError> {
        scheduler.schedule(
            &[folded.dependency()],
            vec![Job::Execute(folded.clone(), output)],
        )
    }
}

pub(super) fn prepare(
    app: &AggregateProgram,
    pairs: &[Claim],
    segments: &[Segment<'_>],
) -> Result<PreparedChildren> {
    let mut scheduler = Scheduler::default();
    let result = scheduler
        .spawn(Entry, Inputs { pairs, segments })
        .map_err(schedule_error)?;
    while let Some(job) = scheduler.pop_ready() {
        match job {
            Job::Prefixes(inputs, output) => {
                scheduler.publish(&output, prepare_prefixes(app, inputs)?)
            }
            Job::Fold(prefixes, output) => {
                let prefixes = take_output(prefixes)?;
                scheduler.publish(&output, prepare_fold(app, prefixes)?)
            }
            Job::Execute(folded, output) => {
                let folded = take_output(folded)?;
                scheduler.publish(&output, execution_frames(app, folded)?)
            }
        }
        .map_err(schedule_error)?;
    }
    take_output(result)
}

fn take_output<T>(hint: Hint<T>) -> Result<T> {
    hint.into_value()
        .ok_or(Error::Statement("missing or shared aggregation scheduler output"))
}

fn schedule_error(error: ScheduleError) -> Error {
    Error::Description(error.to_string())
}

fn prepare_prefixes<'a>(
    app: &AggregateProgram,
    Inputs { pairs, segments }: Inputs<'a>,
) -> Result<Prefixes<'a>> {
    let rows = u32::try_from(pairs.len())
        .map_err(|_| Error::Statement("too many aggregate signature rows"))?;
    let mut start = 0usize;
    let mut ranges = Vec::with_capacity(segments.len());
    let mut ordinals = Vec::with_capacity(segments.len());
    let mut child_count = 0;
    for segment in segments {
        ordinals.push(child_count);
        let count = match segment {
            Segment::Singleton(_) => 1,
            Segment::Child(node) => {
                let len = node.statement.read_once.len();
                if len < 2 || len >= pairs.len() {
                    return Err(Error::Statement(
                        "recursive range must be a proper subrange of at least two rows",
                    ));
                }
                child_count += 1;
                len
            }
        };
        let end = start
            .checked_add(count)
            .filter(|&v| v <= pairs.len())
            .ok_or(Error::Statement("aggregate range bounds"))?;
        ranges.push(start..end);
        start = end;
    }
    if start != pairs.len() {
        return Err(Error::Statement("incomplete aggregate partition"));
    }
    let prefixes = parallel::map_collect(segments.len(), |i| {
        app.prepare_segment(
            pairs,
            &segments[i],
            ranges[i].clone(),
            ordinals[i],
            child_count,
        )
    });
    let mut segment_frames = Vec::with_capacity(prefixes.len());
    let mut children = Vec::with_capacity(child_count);
    let mut replays = Vec::with_capacity(child_count);
    for result in prefixes {
        let (frames, child) = result?;
        segment_frames.push((frames, child.is_some()));
        if let Some((claims, replay)) = child {
            children.push(claims);
            replays.push(replay);
        }
    }
    Ok(Prefixes { rows, ranges, children, replays, segment_frames })
}

fn prepare_fold<'a>(app: &AggregateProgram, prefixes: Prefixes<'a>) -> Result<Folded<'a>> {
    let (fold, output) = if prefixes.children.is_empty() {
        (None, app.verifier.empty_matrix_pair()?)
    } else {
        let fold = app.verifier.prove_child_fold(&prefixes.children)?;
        let output = app.verifier.fold_children(&prefixes.children, &fold)?;
        (Some(fold), output)
    };
    Ok(Folded { prefixes, fold, output })
}

fn execution_frames(
    app: &AggregateProgram,
    Folded { prefixes, fold, output }: Folded<'_>,
) -> Result<PreparedChildren> {
    let Prefixes { rows, ranges, children, replays, segment_frames } = prefixes;
    let child_count = children.len();
    let fold_frames = match &fold {
        Some(proof) => app
            .fold
            .frames(&app.verifier, &children, proof, &output)?,
        None => app.empty_frames(),
    };
    let mut execution_frames = app.empty_frames();
    let key = app.verifier.program_id();
    let words = public_input(key, rows, &output);
    app.partition
        .begin(app.recursive_witness, &mut execution_frames, &words, rows, child_count as u64, key)?;
    let suffixes = app.segment_suffixes(&replays, &children)?;
    let mut suffixes = suffixes.into_iter();
    let leaf_layout = if child_count == 0 {
        app.leaf_layout
    } else {
        XmssLayout::Original
    };
    let mut full = Vec::new();
    for (mut frames, has_child) in segment_frames {
        if leaf_layout != XmssLayout::Original {
            sharing::collect_full(&mut frames, &mut full)?;
        }
        witness::append(&mut execution_frames, frames);
        if has_child {
            for frames in suffixes.next().unwrap() {
                witness::append(&mut execution_frames, frames);
            }
        }
    }
    execution_frames[sharing::PERM].append(&mut full);
    Ok(PreparedChildren {
        ranges,
        children,
        fold,
        output,
        fold_frames,
        execution_frames,
        leaf_layout,
    })
}
