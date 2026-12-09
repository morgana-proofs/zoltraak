//! Scalar stream of the child after the standalone chi prefix. The protocol
//! components own the order of reads and draws. A block owns exactly one
//! overwrite permutation, as in the donor sponge.
#[cfg(feature = "prover")]
use super::field::Kernel;
use super::field::{Assembly, Definition};
use super::{
    field::{Builder, Expr, port, sum, table, wires},
    merkle, sponge,
};
use crate::{E, description::WordSource, transcript::ONE};
use WordSource::Constant as C;

const BLOCK: usize = merkle::END;
// The frequent no-grind blocks can fix both the event schedule and their Keccak rate words.
const FIXED_BLOCKS: [(u64, bool); 4] = [(0, true), (2, true), (4, true), (4, false)];
const START: usize = BLOCK + 1 + FIXED_BLOCKS.len();
pub(super) const END: usize = START + 1;
const STATE: u64 = u64::from_le_bytes(*b"RCSfspos");
const EVENT: u64 = u64::from_le_bytes(*b"RCSfsmsg");
pub(super) const UNUSED: u64 = u64::from_le_bytes(*b"RCSfsnil");
pub(super) const BEGIN: u64 = u64::from_le_bytes(*b"RCSfsbeg");
pub(super) const FINISH: u64 = u64::from_le_bytes(*b"RCSfsend");

pub(super) fn masked(b: &mut Builder, on: &Expr, tag: u64, data: &[WordSource]) -> Vec<WordSource> {
    let tag = b.base(
        on.clone()
            .scale(E::new(tag ^ UNUSED, 0))
            .add(&Expr::lit(E::new(UNUSED, 0))),
    );
    std::iter::once(tag)
        .chain(data.iter().map(|w| {
            let x = b.mul(on.clone(), Expr::word(w));
            b.base(x)
        }))
        .collect()
}
/// Disabled events return zero and preserve their predecessor. Their one
/// dummy tuple cancels on the issuing component itself.
pub(super) struct Cursor {
    pub child: WordSource,
    pub at: WordSource,
}
impl Cursor {
    pub fn read(&mut self, b: &mut Builder) -> Expr {
        self.io(b, Expr::lit(ONE), true, C(0))
    }
    pub fn sample(&mut self, b: &mut Builder, bits: u32) -> Expr {
        self.io(b, Expr::lit(ONE), false, C(bits.into()))
    }
    pub fn io(&mut self, b: &mut Builder, on: Expr, observe: bool, bits: WordSource) -> Expr {
        let flag = b.base(on.clone());
        let old = self.at.clone();
        let event = b.event(old.clone(), flag, observe, bits.clone());
        let disabled = on.clone().plus_one();
        let unchanged = b.mul(
            disabled.clone(),
            Expr::word(&old).add(&Expr::word(&event[0])),
        );
        b.zero(unchanged);
        let v = Expr::pair(&event[1..]);
        let z = b.mul(disabled, v.clone());
        b.zero(z);
        let data = [
            vec![
                self.child.clone(),
                old,
                event[0].clone(),
                C(u64::from(observe)),
                bits,
            ],
            event[1..].to_vec(),
        ]
        .concat();
        let msg = masked(b, &on, EVENT, &data);
        b.left.push(msg);
        b.right.push(vec![C(UNUSED)]);
        self.at = event[0].clone();
        v
    }
}
fn start() -> Definition {
    // child, Keccak count, initial cap. The end position is supplied by the
    // final WHIR check, so an earlier prefix can never be accepted as a proof.
    let mut b = Builder::new(11, 0);
    let w = wires(0, 11);
    let end = b.advice(10);
    b.right.push(port(
        sponge::CAP,
        &[&[w[0].clone(), C(11), w[1].clone()], &w[2..], &[C(0), C(0)]],
    ));
    b.left
        .push(port(STATE, &[&[w[0].clone(), C(0), C(0)], &w[2..]]));
    b.right.push(port(
        STATE,
        &[&[w[0].clone(), end[0].clone(), C(0)], &end[1..]],
    ));
    b.left.push(port(BEGIN, &[&w[..2], &[C(0)]]));
    b.left.push(vec![C(UNUSED)]);
    b.right.push(port(FINISH, &[&w[..1], &end[..1]]));
    b.finish(None, vec![])
}
fn block(fixed: Option<(u64, bool)>) -> Definition {
    // child, position, previous overflow flag, cap, number of ordinary
    // observations, is draw, grinding bits, observation slots, nonce.
    let mut b = Builder::new(25, 0);
    let mut w = wires(0, 25);
    if let Some((observations, draw)) = fixed {
        w[12..15].clone_from_slice(&[C(observations), C(u64::from(draw)), C(0)]);
    }
    let n = table(&mut b, &w[12], 3);
    b.zero(sum(&n[5..]));
    let draw = b.bits(&w[13], 1)[0].clone();
    let grind = table(&mut b, &w[14], 6);
    let nonce = grind[0].clone().plus_one();
    let overflow = draw.clone().plus_one();
    let z = b.mul(overflow.clone(), n[4].clone().plus_one());
    b.zero(z);
    let z = b.mul(overflow.clone(), nonce.clone());
    b.zero(z);
    let z = b.mul(n[4].clone(), nonce.clone());
    b.zero(z);
    let empty = b.mul(n[0].clone(), nonce.clone().plus_one());
    let z = b.mul(Expr::word(&w[2]), empty);
    b.zero(z);
    b.right.push(port(STATE, &[&w[..12]]));
    let mut rate = vec![];
    let mut cur = w[1].clone();
    for j in 0..4 {
        if fixed.is_some_and(|(n, _)| j as u64 >= n) {
            rate.extend([C(0), C(0), C(0), C(0)]);
            continue;
        }
        let on = sum(&n[j + 1..5]);
        let next = b.increment(&cur);
        let val = &w[15 + 2 * j..17 + 2 * j];
        let msg = masked(
            &mut b,
            &on,
            EVENT,
            &[
                vec![w[0].clone(), cur.clone(), next.clone(), C(1), C(0)],
                val.to_vec(),
            ]
            .concat(),
        );
        b.right.push(msg);
        b.left.push(vec![C(UNUSED)]);
        let advance = b.mul(on.clone(), Expr::word(&cur).add(&Expr::word(&next)));
        cur = b.base(Expr::word(&cur).add(&advance));
        let last = b.mul(nonce.clone(), n[j].clone());
        for (v, nn) in val.iter().zip(&w[23..]) {
            let a = b.mul(on.clone(), Expr::word(v));
            let c = b.mul(last.clone(), Expr::word(nn));
            rate.push(b.base(a.add(&c)));
        }
        rate.push(C(0));
        rate.push(b.base(on.add(&last.scale(E::new(4, 0)))));
    }
    rate.extend_from_slice(&w[3..12]);
    let state = b.permute(rate);
    let bits = b.bits(&state[2], 64);
    for (j, v) in bits[..63].iter().enumerate() {
        let z = b.mul(sum(&grind[j + 1..]), v.clone());
        b.zero(z);
    }
    let next = b.increment(&cur);
    let msg = masked(
        &mut b,
        &draw,
        EVENT,
        &[
            vec![w[0].clone(), cur.clone(), next.clone(), C(0), w[14].clone()],
            state[..2].to_vec(),
        ]
        .concat(),
    );
    b.right.push(msg);
    b.left.push(vec![C(UNUSED)]);
    let advance = b.mul(draw, Expr::word(&cur).add(&Expr::word(&next)));
    let pos = b.base(Expr::word(&cur).add(&advance));
    let more = b.base(overflow);
    b.left
        .push(port(STATE, &[&[w[0].clone(), pos, more], &state[16..]]));
    b.finish(None, vec![])
}
pub(super) struct Schedule {
    #[cfg(feature = "prover")]
    start: Kernel,
    #[cfg(feature = "prover")]
    blocks: Vec<Kernel>,
}
impl Schedule {
    pub fn build(p: &mut Assembly) -> Self {
        assert_eq!(p.len(), BLOCK);

        let blocks: Vec<_> = std::iter::once(None)
            .chain(FIXED_BLOCKS.map(Some))
            .map(|kind| p.add(block(kind)))
            .collect();
        let start = p.add(start());
        #[cfg(not(feature = "prover"))]
        let _ = (blocks, start);
        Self {
            #[cfg(feature = "prover")]
            start,
            #[cfg(feature = "prover")]
            blocks,
        }
    }
}
#[cfg(feature = "prover")]
mod witness {
    use super::*;
    use crate::{Error, Result, transcript::ZERO};
    /// Honest overwrite-state and proof cursor. Every event it generates
    /// has a circuit receipt verified by a protocol component and a block.
    pub(in super::super) struct Tape<'a> {
        pub at: u64,
        pub used: usize,
        child: u64,
        stream: &'a [E],
        initial: [u64; 9],
        cap: [u64; 9],
        prev: bool,
        pending: Vec<E>,
        blocks: Vec<Vec<u64>>,
    }
    impl<'a> Tape<'a> {
        pub fn new(id: usize, cap: [u64; 9], stream: &'a [E]) -> Self {
            Self {
                at: 0,
                used: 0,
                child: id as u64,
                stream,
                initial: cap,
                cap,
                prev: false,
                pending: vec![],
                blocks: vec![],
            }
        }
        fn pop(&mut self) -> Result<E> {
            let v = *self
                .stream
                .get(self.used)
                .ok_or(Error::must_not_happen(crate::ErrorPath::Aggregation, "child transcript exhausted"))?;
            self.used += 1;
            Ok(v)
        }
        fn flush(&mut self, draw: bool, bits: u32, nonce: E) -> E {
            let n = self.pending.len();
            let mut args = vec![self.child, self.at - n as u64, u64::from(self.prev)];
            args.extend(self.cap);
            args.extend([n as u64, u64::from(draw), u64::from(bits)]);
            let mut state = [0; 25];
            state[16..].copy_from_slice(&self.cap);
            for j in 0..4 {
                let v = self.pending.get(j).copied().unwrap_or(ZERO);
                args.extend([v.c0, v.c1]);
                if j < n {
                    state[4 * j..4 * j + 4].copy_from_slice(&[v.c0, v.c1, 0, 1]);
                } else if j == n && bits > 0 {
                    state[4 * j..4 * j + 4].copy_from_slice(&[nonce.c0, nonce.c1, 0, 4]);
                }
            }
            args.extend([nonce.c0, nonce.c1]);
            self.blocks.push(args);
            self.pending.clear();
            keccak256::keccak_f(&mut state);
            self.cap.copy_from_slice(&state[16..]);
            self.prev = !draw;
            E::new(state[0], state[1])
        }
        pub fn event(&mut self, at: u64, read: bool, bits: u32) -> Result<Vec<u64>> {
            if at != self.at {
                return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "child transcript cursor"));
            }
            let x = if read {
                if self.pending.len() == 4 {
                    self.flush(false, 0, ZERO);
                }
                let x = self.pop()?;
                self.pending.push(x);
                x
            } else {
                let n = if bits > 0 {
                    if self.pending.len() == 4 {
                        self.flush(false, 0, ZERO);
                    }
                    self.pop()?
                } else {
                    ZERO
                };
                self.flush(true, bits, n)
            };
            self.at += 1;
            Ok(vec![self.at, x.c0, x.c1])
        }
    }
    impl Schedule {
        pub fn frames(&self, frames: &mut [Vec<Vec<u64>>], n: usize, t: &Tape) -> Result<()> {
            if !t.pending.is_empty() || t.used != t.stream.len() {
                return Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "trailing child proof data"));
            }
            let start = [&[t.child, n as u64][..], &t.initial].concat();
            let advice = [&[t.at][..], &t.cap].concat();
            let (f, _) = self.start.run(&start, &advice, |_, _| unreachable!())?;
            f.emit(START, frames);
            for a in &t.blocks {
                let shape = (a[12], a[13] != 0);
                let kind = if a[14] == 0 {
                    FIXED_BLOCKS
                        .iter()
                        .position(|s| *s == shape)
                        .map_or(0, |i| i + 1)
                } else {
                    0
                };
                let (f, _) = self.blocks[kind].run(a, &[], |id, w| {
                    super::super::permutation_frame(frames, id, w)
                })?;
                f.emit(BLOCK + kind, frames);
            }
            Ok(())
        }
    }
}
#[cfg(feature = "prover")]
pub(super) use witness::Tape;
