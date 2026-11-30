//! Scheduling for kernels reused inside a job shared by several components.
//! Only the caller opens a pool dispatch; a worker executes its subloops inline.

#[derive(Clone, Copy)]
pub(super) enum Dispatch {
    Pool,
    Inline,
}

impl Dispatch {
    pub(super) fn workers(self) -> usize {
        match self {
            Self::Pool => parallel::num_threads(),
            Self::Inline => 1,
        }
    }

    pub(super) fn reduce<T: Send, S: Send>(
        self,
        n: usize,
        init: impl Fn() -> S + Sync,
        zero: impl Fn() -> T + Sync,
        step: impl Fn(&mut S, &mut T, usize) + Sync,
        merge: impl Fn(T, T) -> T + Sync,
    ) -> T {
        match self {
            Self::Pool => parallel::map_reduce_with_state(n, init, zero, step, merge),
            Self::Inline => {
                let (mut scratch, mut sum) = (init(), zero());
                for i in 0..n {
                    step(&mut scratch, &mut sum, i);
                }
                sum
            }
        }
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "gfni"
    ))]
    pub(super) fn map<T: Send>(self, n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
        match self {
            Self::Pool => parallel::map_collect(n, f),
            Self::Inline => (0..n).map(f).collect(),
        }
    }
}
