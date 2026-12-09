use super::*;
use crate::verifier::trace::ChildTrace;
use std::ops::Range;

type Frames = Vec<Vec<Vec<u64>>>;

pub(super) fn append(out: &mut [Vec<Vec<u64>>], frames: Frames) {
    for (dest, mut rows) in out.iter_mut().zip(frames) {
        if dest.is_empty() {
            *dest = rows;
        } else {
            dest.append(&mut rows);
        }
    }
}

pub(super) struct Replay<'a> {
    node: &'a NodeProof,
    trace: ChildTrace,
    cap: [u64; 9],
    ood: Vec<u64>,
}

enum Phase {
    Header,
    Shape,
    Tiling,
    Merkle(usize),
    Transcript,
}

impl AggregateProgram {
    pub(super) fn empty_frames(&self) -> Frames {
        vec![vec![]; self.verifier.program().components.len()]
    }

    pub(super) fn prepare_segment<'a>(
        &self,
        pairs: &[Claim],
        segment: &Segment<'a>,
        range: Range<usize>,
        ordinal: usize,
        total: usize,
    ) -> Result<(Frames, Option<(FoldChild, Replay<'a>)>)> {
        let mut out = self.empty_frames();
        let key = self.verifier.program_id();
        let mut args = [
            &[
                pairs.len() as u64,
                range.start as u64,
                ordinal as u64,
                total as u64,
            ][..],
            &key.words(),
        ]
        .concat();
        match segment {
            Segment::Singleton(signature) => {
                self.partition.visit(self.recursive_witness, partition::SINGLE, &args, &mut out)?;
                let start = range.start;
                let run = self.signature_witness.ok_or(Error::must_not_happen(crate::ErrorPath::Aggregation, "XMSS witness kernel is not attached"))?;
                let frames = xmss::XmssProgram::signature_frames(run, start, &pairs[start], signature)?;
                append(&mut out, frames);
                Ok((out, None))
            }
            Segment::Child(node) => {
                if node.statement.log_inv_rate as usize != CHILD_LOG_INV_RATE {
                    return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "child WHIR rate differs from program key"));
                }
                let inherited = crate::error::rejection_result(read_output(&self.verifier, &node.statement), "aggregate public statement")?;
                if !pairs[range.clone()].iter().map(Claim::words).eq(node
                    .statement
                    .read_once
                    .iter()
                    .cloned())
                {
                    return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "child public rows differ from its range"));
                }
                let mut trace = ChildTrace::default();
                let fresh = self.verifier.trace_child(
                    &node.statement,
                    &node.header,
                    &node.proof,
                    &mut trace,
                )?;
                args.push(range.end as u64);
                self.partition.visit(self.recursive_witness, partition::CHILD, &args, &mut out)?;
                self.intake.frames(&mut out, range, ordinal, node)?;
                self.layers
                    .frames(&mut out, ordinal, &trace, &fresh.keccak)?;
                let (cap, ood) = self.sponge.frames(&mut out, ordinal, key, node, &trace)?;
                Ok((
                    out,
                    Some((
                        FoldChild { inherited, fresh },
                        Replay {
                            node,
                            trace,
                            cap,
                            ood,
                        },
                    )),
                ))
            }
        }
    }

    // Each job owns its output frames. Emitting them in child and level
    // order keeps the committed rows independent of the worker count.
    pub(super) fn segment_suffixes(
        &self,
        replays: &[Replay],
        children: &[FoldChild],
    ) -> Result<Vec<Vec<Frames>>> {
        let mut jobs = Vec::new();
        for (i, r) in replays.iter().enumerate() {
            jobs.extend([Phase::Header, Phase::Shape, Phase::Tiling].map(|p| (i, p)));
            let paths = &r.trace.read.openings;
            if r.trace.whir.len() != paths.len() {
                return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "recursive WHIR level count"));
            }
            jobs.extend((0..paths.len()).map(|level| (i, Phase::Merkle(level))));
            jobs.push((i, Phase::Transcript));
        }
        let pieces = parallel::map_collect(jobs.len(), |j| -> Result<Frames> {
            let (i, phase) = &jobs[j];
            let ordinal = *i;
            let r = &replays[ordinal];
            let mut out = self.empty_frames();
            match phase {
                Phase::Header => self.heading.frames(&mut out, ordinal, r.node)?,
                Phase::Shape => self.bounds.frames(&mut out, ordinal, r.node)?,
                Phase::Tiling => self.tiles.frames(&mut out, ordinal, r.node, &r.trace)?,
                Phase::Merkle(level) => self.merkle.level_frames(
                    &mut out,
                    ordinal,
                    *level,
                    &r.trace.whir[*level],
                    &r.trace.read.openings[*level],
                )?,
                Phase::Transcript => {
                    let child = ChildWitness {
                        app: self,
                        ordinal,
                        node: r.node,
                        trace: &r.trace,
                        claims: &children[ordinal],
                    };
                    let mut tape = transcript::Tape::new(
                        ordinal,
                        r.cap,
                        &r.trace.read.scalars[r.trace.prefix_end..],
                    );
                    let (tree, params) = self.common.frames(
                        &mut out,
                        ordinal,
                        r.node,
                        &self.verifier.program().components,
                        &mut tape,
                    )?;
                    let logical = self
                        .gate
                        .frames(&mut out, &child, &tree, &params, &mut tape)?;
                    let (pcs, term) = self
                        .closing
                        .frames(&mut out, &child, &logical, &r.ood, &mut tape)?;
                    self.whir.frames(&mut out, &child, &pcs, &term, &mut tape)?;
                    self.ledger
                        .frames(&mut out, r.trace.rounds[0].count, &tape)?;
                }
            }
            Ok(out)
        });
        let mut per_child = vec![vec![]; children.len()];
        for ((i, _), piece) in jobs.into_iter().zip(pieces) {
            per_child[i].push(piece?);
        }
        Ok(per_child)
    }
}
