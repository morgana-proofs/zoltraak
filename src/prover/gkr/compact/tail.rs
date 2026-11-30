//! Field-table jobs borrow plain scratch slices; Rc owners and guards stay on the caller.

use super::super::dispatch::Dispatch;
use super::super::layer::TailState;
use super::*;

struct Initial<'a> {
    source: &'a CompactCircuit,
    index: usize,
    field: Arc<PowerField>,
    weights: &'a [F128],
    point: &'a [F128],
    s: F128,
}
impl Initial<'_> {
    fn run(
        &self,
        scratch: &mut Scratch,
        challenges: &[F128],
        dispatch: Dispatch,
    ) -> (TailState, TailMessage) {
        let full = self.source.written() / 16;
        let partial = self.source.written() % 16;
        let maps =
            (full != 0 || partial > 8).then(|| TableMaps::new(&self.field, self.s, challenges, 16));
        let last = (partial != 0 && partial <= 8)
            .then(|| TableMaps::new(&self.field, self.s, challenges, partial.next_power_of_two()));
        let layout = self.source.layout(self.index);
        let bits = layout.pool_width;
        TailState::from_rows(
            self.field.clone(),
            self.weights,
            self.s,
            layout,
            1 << (self.point.len() - SKIP),
            self.source.written().div_ceil(16),
            scratch,
            &self.point[SKIP + 1..],
            dispatch,
            |rows, r| {
                for (i, row) in rows.chunks_exact_mut(2 * bits).enumerate() {
                    let maps = if r + i < full || partial > 8 {
                        maps.as_ref().unwrap()
                    } else {
                        last.as_ref().unwrap()
                    };
                    maps.row(self.source, self.index, 16 * (r + i), row, bits);
                }
            },
        )
    }
}

impl CompactLayer {
    pub(in super::super) fn start_tails(
        layers: &mut [(usize, &mut Self)],
        challenges: &[F128],
    ) -> TailMessage {
        let _span = tracing::info_span!("R1CS tables").entered();
        let scratch = layers
            .iter()
            .map(|(_, l)| l.scratch.clone())
            .collect::<Vec<_>>();
        let mut guards = scratch.iter().map(|s| s.borrow_mut()).collect::<Vec<_>>();
        let initial = layers
            .iter_mut()
            .map(|(_, l)| Initial {
                source: &l.source,
                index: l.index,
                field: l.field.take().unwrap(),
                weights: &l.weights,
                point: &l.point,
                s: l.s,
            })
            .collect::<Vec<_>>();
        let mut jobs = initial
            .into_iter()
            .zip(&mut guards)
            .map(|(input, scratch)| (input, &mut **scratch, None))
            .collect::<Vec<_>>();
        if jobs.len() == 1 {
            let (input, scratch, out) = &mut jobs[0];
            *out = Some(input.run(scratch, challenges, Dispatch::Pool));
        } else {
            parallel::chunks_mut(&mut jobs, 1, |_, jobs| {
                let (input, scratch, out) = &mut jobs[0];
                *out = Some(input.run(scratch, challenges, Dispatch::Inline));
            });
        }
        let results = jobs
            .into_iter()
            .map(|(_, _, out)| out.unwrap())
            .collect::<Vec<_>>();
        drop(guards);
        let mut messages = Vec::with_capacity(layers.len());
        for ((_, layer), (state, message)) in layers.iter_mut().zip(results) {
            layer.tail = Some(Tail::from_state(state, layer.scratch.clone()));
            messages.push(message);
        }
        super::super::combine(messages)
    }

    pub(in super::super) fn fold_tails(
        layers: &mut [(usize, &mut Self)],
        challenges: &[F128],
        later: &[F128],
    ) -> TailMessage {
        let _span = tracing::info_span!("R1CS tail").entered();
        let scratch = layers
            .iter()
            .map(|(_, l)| l.tail.as_ref().unwrap().scratch())
            .collect::<Vec<_>>();
        let mut guards = scratch.iter().map(|s| s.borrow_mut()).collect::<Vec<_>>();
        let mut jobs = layers
            .iter_mut()
            .zip(&mut guards)
            .map(|((_, layer), scratch)| {
                (
                    layer.tail.as_mut().unwrap().state_mut(),
                    &mut **scratch,
                    None,
                )
            })
            .collect::<Vec<_>>();
        if jobs.iter().all(|(state, _, _)| state.is_single()) {
            for (state, scratch, out) in &mut jobs {
                *out = Some(state.fold(challenges, later, scratch, Dispatch::Inline));
            }
        } else if jobs.len() == 1 {
            let (state, scratch, out) = &mut jobs[0];
            *out = Some(state.fold(challenges, later, scratch, Dispatch::Pool));
        } else {
            parallel::chunks_mut(&mut jobs, 1, |_, jobs| {
                let (state, scratch, out) = &mut jobs[0];
                *out = Some(state.fold(challenges, later, scratch, Dispatch::Inline));
            });
        }
        super::super::combine(jobs.into_iter().map(|(_, _, out)| out.unwrap()))
    }

    pub(in super::super) fn terminals(layers: &[(usize, &mut Self)]) -> Vec<[Vec<F128>; 3]> {
        let _span = tracing::info_span!("R1CS terminals").entered();
        let scratch = layers
            .iter()
            .map(|(_, l)| l.tail.as_ref().unwrap().scratch())
            .collect::<Vec<_>>();
        let guards = scratch.iter().map(|s| s.borrow()).collect::<Vec<_>>();
        let jobs = layers
            .iter()
            .zip(&guards)
            .map(|((_, layer), scratch)| (layer.tail.as_ref().unwrap().state(), &**scratch))
            .collect::<Vec<_>>();
        parallel::map_collect(jobs.len(), |i| jobs[i].0.terminal(jobs[i].1))
    }
}
