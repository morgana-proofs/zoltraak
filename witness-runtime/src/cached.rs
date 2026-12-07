//! Register storage and readiness tracking for compiled output groups.

use std::ops::Range;

use crate::{
    NativeError,
    scheduler::{Hint, Scheduler},
};

/// An output of a compiled component instance. Reply ports are instance-local.
#[derive(Debug, PartialEq, Eq)]
pub enum Event {
    Call { target: u32, arguments: Vec<u64>, reply: usize, reply_words: usize },
    Advice { site: &'static str, context: Vec<u64>, reply: usize, reply_words: usize },
    ReturnedWord { index: usize, value: u64 },
    CommittedFrame { component: u32, words: Vec<u64> },
}

pub struct RegisterCache {
    registers: Vec<u64>,
    scheduler: Scheduler<usize>,
    inputs: Vec<Hint<()>>,
    destinations: &'static [Range<usize>],
    requested: Vec<bool>,
}

impl RegisterCache {
    pub fn new(
        registers: usize,
        destinations: &'static [Range<usize>],
        preimages: &[&[usize]],
    ) -> Self {
        let mut scheduler = Scheduler::default();
        let inputs: Vec<_> = destinations.iter().map(|_| scheduler.hint()).collect();
        for (group, preimage) in preimages.iter().enumerate() {
            let dependencies: Vec<_> = preimage.iter()
                .map(|&input| inputs[input].dependency())
                .collect();
            scheduler.schedule(&dependencies, vec![group]).expect("local cache ports");
        }
        Self {
            registers: vec![0; registers],
            scheduler,
            inputs,
            destinations,
            requested: vec![false; destinations.len()],
        }
    }

    pub fn registers(&mut self) -> &mut [u64] {
        &mut self.registers
    }

    pub fn request(&mut self, input: usize) {
        self.requested[input] = true;
    }

    pub fn supply(&mut self, input: usize, words: &[u64]) -> Result<(), NativeError> {
        let destination = self.destinations.get(input).ok_or(NativeError::InvalidArguments)?;
        if destination.len() != words.len()
            || !self.requested[input]
            || self.inputs[input].value().is_some()
        {
            return Err(NativeError::InvalidArguments);
        }
        self.registers[destination.clone()].copy_from_slice(words);
        self.scheduler.publish(&self.inputs[input], ()).expect("checked cache input");
        Ok(())
    }

    pub fn pop_ready(&mut self) -> Option<usize> {
        self.scheduler.pop_ready()
    }
}
