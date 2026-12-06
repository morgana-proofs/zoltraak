//! Readiness tracking for typed witness ports.
//!
//! A program supplies its own job enum and executes ready jobs with a match.
//! Component state and private witness cells live with those jobs' instances.

use std::{
    collections::{HashMap, VecDeque},
    fmt,
    marker::PhantomData,
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT_SCHEDULER: AtomicUsize = AtomicUsize::new(0);

/// A single-assignment port with a statically known payload.
pub struct Hint<T> {
    owner: usize,
    id: usize,
    value: Option<T>,
}

impl<T> Hint<T> {
    pub fn value(&self) -> Option<&T> {
        self.value.as_ref()
    }

    /// Erases only the payload type for readiness bookkeeping.
    pub fn dependency(&self) -> Dependency<'_> {
        Dependency {
            owner: self.owner,
            id: self.id,
            ready: self.value.is_some(),
            borrow: PhantomData,
        }
    }
}

/// A short-lived readiness reference to a port. It carries no payload.
#[derive(Clone, Copy)]
pub struct Dependency<'a> {
    owner: usize,
    id: usize,
    ready: bool,
    borrow: PhantomData<&'a ()>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScheduleError {
    ForeignHint,
    AlreadyPublished,
}

impl fmt::Display for ScheduleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::ForeignHint => "hint belongs to another witness scheduler",
            Self::AlreadyPublished => "witness hint was already published",
        })
    }
}

impl std::error::Error for ScheduleError {}

struct Group<J> {
    remaining: usize,
    jobs: Vec<J>,
}

/// Schedules compiled jobs when their preimage of witness ports is available.
pub struct Scheduler<J> {
    owner: usize,
    next_hint: usize,
    waiting_on: HashMap<usize, Vec<usize>>,
    groups: Vec<Option<Group<J>>>,
    free_groups: Vec<usize>,
    ready: VecDeque<J>,
}

impl<J> Default for Scheduler<J> {
    fn default() -> Self {
        let owner = NEXT_SCHEDULER
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
            .expect("witness scheduler IDs exhausted");
        Self {
            owner,
            next_hint: 0,
            waiting_on: HashMap::new(),
            groups: Vec::new(),
            free_groups: Vec::new(),
            ready: VecDeque::new(),
        }
    }
}

impl<J> Scheduler<J> {
    pub fn hint<T>(&mut self) -> Hint<T> {
        let id = self.next_hint;
        self.next_hint = id.checked_add(1).expect("witness hint IDs exhausted");
        Hint {
            owner: self.owner,
            id,
            value: None,
        }
    }

    /// Registers jobs that share one concrete preimage. Already published ports
    /// satisfy their dependencies immediately. Repeated ports count once.
    pub fn schedule(
        &mut self,
        preimage: &[Dependency<'_>],
        jobs: Vec<J>,
    ) -> Result<(), ScheduleError> {
        if preimage.iter().any(|input| input.owner != self.owner) {
            return Err(ScheduleError::ForeignHint);
        }
        if jobs.is_empty() {
            return Ok(());
        }

        let mut missing: Vec<_> = preimage
            .iter()
            .filter(|input| !input.ready)
            .map(|input| input.id)
            .collect();
        missing.sort_unstable();
        missing.dedup();
        if missing.is_empty() {
            self.ready.extend(jobs);
            return Ok(());
        }

        let group = Group {
            remaining: missing.len(),
            jobs,
        };
        let id = if let Some(id) = self.free_groups.pop() {
            self.groups[id] = Some(group);
            id
        } else {
            let id = self.groups.len();
            self.groups.push(Some(group));
            id
        };
        for input in missing {
            self.waiting_on.entry(input).or_default().push(id);
        }
        Ok(())
    }

    /// Stores the payload and clears this port from all waiting preimages.
    pub fn publish<T>(&mut self, hint: &mut Hint<T>, value: T) -> Result<(), ScheduleError> {
        if hint.owner != self.owner {
            return Err(ScheduleError::ForeignHint);
        }
        if hint.value.is_some() {
            return Err(ScheduleError::AlreadyPublished);
        }
        hint.value = Some(value);
        if let Some(waiters) = self.waiting_on.remove(&hint.id) {
            for id in waiters {
                let group = self.groups[id].as_mut().expect("live subscriber");
                group.remaining -= 1;
                if group.remaining == 0 {
                    let group = self.groups[id].take().expect("ready subscriber");
                    self.ready.extend(group.jobs);
                    self.free_groups.push(id);
                }
            }
        }
        Ok(())
    }

    /// Removes the next ready job. Publishing never executes component code.
    pub fn pop_ready(&mut self) -> Option<J> {
        self.ready.pop_front()
    }

    /// Groups still waiting for input. A driver can inspect this after draining
    /// the ready queue to distinguish completion from missing external inputs.
    pub fn pending_groups(&self) -> usize {
        self.groups.len() - self.free_groups.len()
    }
}
