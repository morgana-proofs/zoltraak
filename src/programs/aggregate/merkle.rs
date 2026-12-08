//! One authenticated tree per WHIR level. A node hashes its ordered children
//! and passes its authentication to each queried subtree. Repeated row indices
//! share a leaf through a binary fork. Every edge strictly increases rank.
#[cfg(feature = "prover")]
use crate::{literal_id, programs::xmss_dsl::circuit::{self as components, REGISTRY}};
#[cfg(feature = "prover")]
use super::field::Kernel;
use super::{
    field::{Assembly, Backend, Builder, Definition, Expr, fields, port, wires},
    partition, tiling,
};
use crate::{
    description::WordSource::Constant as C,
    dsl::typed::{ComponentBuilder, Scope, Word, lower_with},
};

const BASE: usize = tiling::END;
const EXT: usize = BASE + 1;
pub(super) const LEFT: usize = EXT + 1;
const FORK: usize = LEFT + 3;
pub(super) const END: usize = FORK + 1;
pub(super) const AUTH: u64 = u64::from_le_bytes(*b"RCSmauth");
pub(super) const QUERY: u64 = u64::from_le_bytes(*b"RCSqry01");
pub(super) const VALUE: u64 = u64::from_le_bytes(*b"RCSqval1");
const CHILD_BITS: u8 = 32;
const LEVEL_BITS: u8 = 3;
const POSITION_SHIFT: u8 = CHILD_BITS + LEVEL_BITS;

/// Both two-digest Merkle hashes and XMSS short hashes have zero capacity
/// lanes and a sparse rate block. Group whole permutation calls into dyadic
/// blocks so their zero lanes can be omitted from the commitment. Public
/// counts determine the layout. The call bus permits any matching row order.
#[cfg(feature = "prover")]
pub(super) fn group_hash_inputs(
    frames: &mut [Vec<Vec<u64>>],
) -> crate::Result<Option<crate::verifier::prover::KeccakInputBlocks>> {
    let branches: usize = frames[LEFT..FORK].iter().map(Vec::len).sum();
    let short = frames[literal_id!(REGISTRY; components::sponge_short)].len();
    let mut sparse = branches + short;
    let lanes: &'static [(usize, usize)] = if short == 0 {
        &[(0, 9), (16, 17)]
    } else {
        &[(0, 11), (16, 17)]
    };
    let rows = &mut frames[partition::PERM];
    let n = rows.len();
    let mut selected = 0;
    let mut blocks = n;
    while blocks != 0 {
        let size = 1 << blocks.ilog2();
        blocks -= size;
        if size <= sparse {
            selected += size;
            sparse -= size;
        }
    }
    if selected == 0 {
        return Ok(None);
    }
    let fits = |r: &[u64]| {
        r.len() == 50
            && r[25 + lanes[0].1..25 + 16]
                .iter()
                .chain(&r[25 + 17..])
                .all(|&v| v == 0)
    };
    // The highest bit on which i and n differ is this block's free width.
    let chosen = |i: usize| selected & (1 << (n ^ i).ilog2()) != 0;
    let mut donors = (0..n).filter(|&i| !chosen(i));
    for i in (0..n).filter(|&i| chosen(i)) {
        if !fits(&rows[i]) {
            let j = donors
                .find(|&j| fits(&rows[j]))
                .ok_or(crate::Error::Statement("missing sparse Keccak inputs"))?;
            rows.swap(i, j);
        }
    }
    Ok(Some(crate::verifier::prover::KeccakInputBlocks {
        instances: selected,
        lanes,
    }))
}

fn query(mode: Backend, first: bool) -> Definition {
    let folds = if first {
        leanvm_verifier::INITIAL_FOLDING_FACTOR
    } else {
        leanvm_verifier::SUBSEQUENT_FOLDING_FACTOR
    };
    // child, level, ordinal, sampled index, block length, alpha/beta pairs
    let n = 5 + 4 * folds;
    let mut b = Builder::new(mode, n + 1, 0);
    let w = wires(0, n);
    let rank = wires(n, 1);
    b.right.push(port(QUERY, &[&[C(u64::from(!first))], &w]));
    let raw = b.advice((1 << folds) * if first { 1 } else { 2 });
    let digest = b.hash(&raw);
    let pos = b.base(Expr::word(&w[3]).add(&Expr::word(&w[4])));
    b.right.push(port(AUTH, &[&w[..2], &[pos], &rank, &digest]));
    let mut r = if first {
        raw.iter().rev().map(Expr::word).collect()
    } else {
        fields(&raw)
    };
    for ab in w[5..].chunks_exact(4) {
        let scale = b
            .mul(Expr::pair(&ab[2..]), Expr::word(&w[3]))
            .add(&Expr::pair(&ab[..2]));
        r = r
            .chunks_exact(2)
            .map(|p| b.mul(scale.clone(), p[0].clone()).add(&p[1]))
            .collect();
    }
    let value = b.field(r.pop().unwrap());
    b.left.push(port(VALUE, &[&w[..4], &value]));
    b.finish(None, vec![])
}

// A bit shift in the tuple map proves next = 2*rank+1 without wraparound.
// This also rules out a disconnected fork supplying its own input.
fn ranks<'scope>(b: &mut Scope<'scope>, word: Word<'scope>) -> (Word<'scope>, Word<'scope>) {
    let [rank] = b.slice_words([&word], 0, 63);
    let [twice] = b.rotate_words_left([&rank], 1);
    let [next] = b.xor_words([&twice], [&Word::constant(1)]);
    (rank, next)
}

fn branch(children: usize) -> Definition {
    let definition = lower_with(10, |b| {
        let [key, stamp] = b.input_words();
        let [child] = b.slice_words([&key], 0, CHILD_BITS);
        let [level] = b.slice_words([&key], CHILD_BITS, LEVEL_BITS);
        let [parent] = b.slice_words([&key], POSITION_SHIFT, 64 - POSITION_SHIFT);
        let (rank, next) = ranks(b, stamp);
        let digests = b.input_words::<8>();
        let mut state = [Word::constant(0); 25];
        state[..8].copy_from_slice(&digests);
        state[8] = Word::constant(1);
        state[16] = Word::constant(1 << 63);
        let hash = b.call::<25>(&Word::constant(partition::PERM as u64), &state);
        b.receive_words(AUTH, &[&[child, level, parent, rank][..], &hash[..4]].concat());
        let [left] = b.rotate_words_left([&parent], 1);
        for j in 0..2 {
            if children & (1 << j) != 0 {
                let [pos] = b.xor_words([&left], [&Word::constant(j as u64)]);
                b.send_words(
                    AUTH,
                    &[&[child, level, pos, next][..], &digests[4 * j..4 * j + 4]].concat(),
                );
            }
        }
        b.return_words(&hash[..4]);
    }).expect("valid Merkle branch definition");
    Definition::word(None, 10, 4, definition)
}

fn fork() -> Definition {
    let definition = lower_with(8, |b| {
        let w = b.input_words::<8>();
        let (rank, next) = ranks(b, w[3]);
        b.receive_words(AUTH, &[&w[..3], &[rank], &w[4..]].concat());
        let child = [&w[..3], &[next], &w[4..]].concat();
        b.send_words(AUTH, &child);
        b.send_words(AUTH, &child);
    }).expect("valid Merkle fork definition");
    Definition::word(None, 8, 0, definition)
}

pub(super) struct Rows {
    #[cfg(feature = "prover")]
    rows: [Kernel; 2],
    #[cfg(feature = "prover")]
    branches: [Kernel; 3],
    #[cfg(feature = "prover")]
    fork: Kernel,
}

impl Rows {
    pub fn build(p: &mut Assembly) -> Self {
        assert_eq!(p.len(), BASE);
        let rows = [true, false].map(|first| p.add(query(p.mode, first)));
        let branches = [1, 2, 3].map(|mask| p.add(branch(mask)));
        let fork = p.add(fork());
        #[cfg(not(feature = "prover"))]
        let _ = (rows, branches, fork);
        Self {
            #[cfg(feature = "prover")]
            rows,
            #[cfg(feature = "prover")]
            branches,
            #[cfg(feature = "prover")]
            fork,
        }
    }
}

#[cfg(feature = "prover")]
mod witness;

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use crate::dsl::Stage;

    #[test]
    fn compact_hash_blocks_follow_public_counts_and_preserve_whole_calls() {
        let mut frames = vec![vec![]; END];
        frames[LEFT] = vec![vec![]; 5];
        let mut calls = vec![vec![0; 50]; 15];
        for (i, r) in calls.iter_mut().enumerate() {
            r[0] = i as u64;
            r[25 + 11] = u64::from(i >= 6);
        }
        frames[partition::PERM] = calls.clone();
        let blocks = group_hash_inputs(&mut frames).unwrap().unwrap();
        assert_eq!(blocks.instances, 4 + 1);
        let rows = &mut frames[partition::PERM];
        for i in [8, 9, 10, 11, 14] {
            assert_eq!(rows[i][25 + 11], 0);
        }
        rows.sort_by_key(|r| r[0]);
        assert_eq!(*rows, calls);
        rows[4][25 + 11] = 1;
        rows[5][25 + 11] = 1;
        assert!(group_hash_inputs(&mut frames).is_err());

        // XMSS additionally uses lanes 9 and 10. In a mixed node those
        // words must survive grouping, including in calls moved into a block.
        frames[LEFT].truncate(2);
        frames[literal_id!(REGISTRY; components::sponge_short)] = vec![vec![]; 3];
        let rows = &mut frames[partition::PERM];
        for r in &mut rows[..5] {
            r[25 + 10] = 1;
            r[25 + 11] = 0;
        }
        let expected = rows.clone();
        let blocks = group_hash_inputs(&mut frames).unwrap().unwrap();
        assert_eq!(blocks.instances, 5);
        assert_eq!(blocks.lanes, &[(0, 11), (16, 17)]);
        let rows = &mut frames[partition::PERM];
        assert!([8, 9, 10, 11, 14].iter().all(|&i| rows[i][25 + 11] == 0));
        rows.sort_by_key(|r| r[0]);
        let mut expected = expected;
        expected.sort_by_key(|r| r[0]);
        assert_eq!(*rows, expected);
    }

    #[test]
    fn repeated_row_authentication_strictly_increases_rank_even_at_the_word_boundary() {
        let Definition::Word { body, .. } = fork() else {
            unreachable!()
        };
        let c = body.compile(0, &[]).unwrap();
        for stamp in [0, 1, 31, u64::MAX / 2, 1 << 63, u64::MAX] {
            let Stage::Finished(run) = c.kernel.start(&[7, 3, 9, stamp, 1, 2, 3, 4]).unwrap()
            else {
                unreachable!()
            };
            let frame = &run.frames[0].1;
            let eval = |t: &crate::description::Tuple| {
                t.iter().map(|w| w.evaluate(frame)).collect::<Vec<_>>()
            };
            let from = eval(&c.component.right[0]);
            assert_eq!(from, [AUTH, 7, 3, 9, stamp & (u64::MAX >> 1), 1, 2, 3, 4]);
            let mut expected = from.clone();
            expected[4] = 2 * from[4] + 1;
            assert!(expected[4] > from[4]);
            assert_eq!(
                c.component.left.iter().map(eval).collect::<Vec<_>>(),
                [expected.clone(), expected]
            );
        }
    }
}
