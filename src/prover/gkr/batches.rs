//! Bound the encoded working set while keeping operations that share operands together.

use std::collections::{BTreeSet, HashMap, VecDeque};

pub struct Batch {
    pub inputs: Vec<usize>,
    pub operations: Vec<usize>,
}

pub fn compile(dependencies: &[Vec<usize>]) -> Vec<Batch> {
    const GROUP_LIMIT: usize = 16;
    let mut users = HashMap::<usize, Vec<usize>>::new();
    for (i, inputs) in dependencies.iter().enumerate() {
        for &input in inputs {
            users.entry(input).or_default().push(i);
        }
    }
    let mut assigned = vec![false; dependencies.len()];
    let mut batches = Vec::new();
    for first in 0..dependencies.len() {
        if assigned[first] {
            continue;
        }
        let mut pending = VecDeque::from([first]);
        let mut queued = BTreeSet::from([first]);
        let mut inputs = BTreeSet::new();
        let mut operations = Vec::new();
        while let Some(i) = pending.pop_front() {
            if assigned[i] {
                continue;
            }
            let additional = dependencies[i]
                .iter()
                .filter(|&s| !inputs.contains(s))
                .count();
            if !operations.is_empty() && inputs.len() + additional > GROUP_LIMIT {
                continue;
            }
            assigned[i] = true;
            operations.push(i);
            for &input in &dependencies[i] {
                if inputs.insert(input) {
                    for &next in &users[&input] {
                        if !assigned[next] && queued.insert(next) {
                            pending.push_back(next);
                        }
                    }
                }
            }
        }
        batches.push(Batch {
            inputs: inputs.into_iter().collect(),
            operations,
        });
    }
    batches
}
