//! Witness extraction for the recursive WHIR query components. The donor
//! verifies the proof once before this second transcript walk.
use crate::{Digest, E, Result, transcript::ProofTranscript};
#[derive(Debug)]
pub(crate) struct Level {
    pub root: Digest,
    pub depth: usize,
    pub rounds: Vec<[E; 2]>,
    pub queries: Vec<u64>,
    pub tail: Vec<E>,
}
pub(crate) fn read(
    t: &mut ProofTranscript,
    mut root: Digest,
    stack: usize,
    lanes: usize,
    rate: usize,
) -> Result<Vec<Level>> {
    let c = leanvm_verifier::derive_config(stack, rate)?;
    t.sample(); // stacked claim combination
    let mut out = vec![];
    let mut mu = stack;
    for (i, &folds) in c.folds.iter().enumerate() {
        let mut rounds = Vec::with_capacity(folds);
        for _ in 0..folds {
            t.next_scalars(4)?;
            t.grind_check(leanvm_verifier::FOLD_GRINDING_BITS)?;
            rounds.push([t.sample(), t.sample()]);
        }
        mu -= folds;
        let depth = mu + c.log_inv_rates[i];
        let last = i + 1 == c.folds.len();
        let mut next = root;
        if last {
            t.next_scalars((1 << mu) + folds)?;
        } else {
            next = Digest::from_halves(t.next_scalar()?, t.next_scalar()?);
            t.next_scalars(folds)?;
            t.grind_check(leanvm_verifier::OOD_GRINDING_BITS)?;
            t.samples(mu);
            t.next_scalar()?;
        }
        t.grind_check(leanvm_verifier::QUERY_GRINDING_BITS)?;
        let n = c.queries[i];
        let mut queries = Vec::with_capacity(n);
        while queries.len() < n {
            let r = t.sample();
            let bits = u128::from(r.c0) | (u128::from(r.c1) << 64);
            for j in 0..(128 / depth).min(n - queries.len()) {
                queries.push((bits >> (j * depth)) as u64 & ((1 << depth) - 1));
            }
        }
        if !last {
            t.sample();
        }
        t.merkle(
            root,
            1 << depth,
            &queries,
            if i == 0 { lanes } else { 2 << folds },
            (1 << folds) * if i == 0 { 1 } else { 2 },
        )?;
        let mut tail = vec![];
        if last {
            for _ in 0..mu {
                t.next_scalars(2)?;
                tail.push(t.sample());
            }
        }
        out.push(Level {
            tail,
            root,
            depth,
            rounds,
            queries,
        });

        root = next;
    }
    Ok(out)
}
