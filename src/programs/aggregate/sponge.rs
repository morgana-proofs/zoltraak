//! Fiat–Shamir through the standalone Keccak prefix, including the upstream
//! overwrite sponge's pending output scalar and its nonce/challenge convention.
#[cfg(feature = "prover")]
use super::field::Kernel;
use super::field::{Assembly, Backend, Definition};
use super::{
    field::{Builder, Expr, fields, sum, wires},
    keccak, partition,
};
use crate::{
    Component, E,
    description::{FieldAffine, Relation, WordSource},
};
use WordSource::Constant as C;
use leanvm_verifier::keccak::PRODUCT_BITS;
const OPEN: usize = keccak::END;
const LAYER: usize = OPEN + 1;
const IDENTITY: usize = LAYER + 1;
pub(super) const END: usize = IDENTITY + 1;
pub(super) const START: u64 = u64::from_le_bytes(*b"RCSseed1");
pub(super) const HEADER: u64 = u64::from_le_bytes(*b"RCShdr01");
pub(super) const CAP: u64 = u64::from_le_bytes(*b"RCScap01");
pub(super) const OOD: u64 = u64::from_le_bytes(*b"RCSood01");
pub(super) const OUTPUT: u64 = u64::from_le_bytes(*b"RCSkout1");
fn tag(t: u64, v: Vec<WordSource>) -> Vec<WordSource> {
    [vec![C(t)], v].concat()
}
fn scalar(v: &[WordSource]) -> Vec<WordSource> {
    [v.to_vec(), vec![C(0), C(1)]].concat()
}
fn nonce(v: &[WordSource]) -> Vec<WordSource> {
    [v.to_vec(), vec![C(0), C(4)]].concat()
}
fn select(b: &mut Builder, s: &Expr, yes: &[WordSource], no: &[WordSource]) -> Vec<WordSource> {
    assert_eq!(yes.len(), no.len());
    yes.iter()
        .zip(no)
        .map(|(a, c)| {
            if a == c {
                return c.clone();
            }
            let diff = Expr::word(a).add(&Expr::word(c));
            let t = b.mul(s.clone(), diff);
            b.base(t.add(&Expr::word(c)))
        })
        .collect()
}
fn duplex(
    b: &mut Builder,
    cap: &[WordSource],
    mut rate: Vec<WordSource>,
    when: Option<&Expr>,
) -> Vec<WordSource> {
    assert!(rate.len() <= 16);
    rate.resize(16, C(0));
    rate.extend_from_slice(cap);
    let target = when.map_or(C(partition::PERM as u64), |s| {
        let value = s
            .clone()
            .scale(E::new((partition::PERM ^ IDENTITY) as u64, 0))
            .add(&Expr::lit(E::new(IDENTITY as u64, 0)));
        b.base(value)
    });
    b.call(target, rate, 25)
}
fn only_if(b: &mut Builder, s: &Expr, a: &[WordSource], c: &[WordSource]) {
    for (v, w) in a.iter().zip(c) {
        let z = b.mul(s.clone(), Expr::word(v).add(&Expr::word(w)));
        b.zero(z);
    }
}
fn zero_low(b: &mut Builder, w: &WordSource, n: usize) {
    let bits = b.bits(w, 64);
    for x in &bits[..n] {
        b.zero(x.clone());
    }
}
fn power_flags(b: &mut Builder, n: &WordSource, max: usize) -> Vec<Expr> {
    let bs = b.bits(n, max + 1);
    b.nonzero(Expr::word(n));
    for v in &bs[..max] {
        let e = b.mul(bs[max].clone(), v.clone());
        b.zero(e);
    }
    (0..max)
        .map(|i| keccak::larger_than_pow2(b, &bs, i))
        .collect()
}
fn open(mode: Backend, max_y: usize) -> Definition {
    // ordinal, self key, Keccak count, stacked log, header digest
    let mut b = Builder::new(mode, 11, 9);
    let w = wires(0, 11);
    let id = &w[0];
    let key = &w[1..5];
    let n = &w[5];
    let d = &w[6];
    let digest = &w[7..];
    b.right
        .push(tag(START, [vec![id.clone()], key.to_vec()].concat()));
    b.right.push(tag(
        HEADER,
        [vec![id.clone(), n.clone(), d.clone()], digest.to_vec()].concat(),
    ));
    let active = power_flags(&mut b, n, max_y);
    let dbits = b.bits(d, 5);
    let dd = b.eq_table(&dbits);
    let min = leanvm_verifier::MIN_STACKED_LOG;
    let max = leanvm_verifier::MAX_STACKED_LOG;
    b.zero(sum(&dd[..min]));
    b.zero(sum(&dd[max + 1..]));
    let mut seed = [key, digest].concat();
    seed.resize(25, C(0));
    let start = b.permute(seed);
    // Two root scalars, OOD nonce, OOD value, prefix query nonce, output opening.
    let raw = b.advice(12);
    let cap = &start[16..];
    let mut state = duplex(
        &mut b,
        cap,
        [scalar(&raw[..2]), scalar(&raw[2..4]), nonce(&raw[4..6])].concat(),
        None,
    );
    zero_low(
        &mut b,
        &state[2],
        leanvm_verifier::OOD_GRINDING_BITS as usize,
    );
    let mut ood = state[..2].to_vec();
    for j in 1..max {
        if j < min {
            state = duplex(&mut b, &state[16..], vec![], None);
            ood.extend_from_slice(&state[..2]);
        } else {
            let live = sum(&dd[j + 1..]);
            state = duplex(&mut b, &state[16..], vec![], Some(&live));
            ood.extend(select(&mut b, &live, &state[..2], &[C(0), C(0)]));
        }
    }
    b.left.push(tag(
        OOD,
        [
            vec![id.clone(), d.clone()],
            raw[..4].to_vec(),
            ood,
            raw[6..8].to_vec(),
        ]
        .concat(),
    ));
    let mut state = duplex(
        &mut b,
        &state[16..],
        [scalar(&raw[6..8]), nonce(&raw[8..10])].concat(),
        None,
    );
    let pow = b.bits(&state[2], 64);
    b.zero(pow[0].clone());
    for (j, axis) in [(1, 4), (2, 20)] {
        if let Some(a) = active.get(axis) {
            let v = b.mul(a.clone(), pow[j].clone());
            b.zero(v);
        }
    }
    let mut current = state[..2].to_vec();
    let mut instance = vec![];
    for live in &active {
        instance.extend(select(&mut b, live, &current, &[C(0), C(0)]));
        state = duplex(&mut b, &state[16..], vec![], Some(live));
        current = select(&mut b, live, &state[..2], &current);
    }
    let segment = current;
    let mut wire = vec![];
    for _ in 0..11 {
        state = duplex(&mut b, &state[16..], vec![], None);
        wire.extend_from_slice(&state[..2]);
    }
    let cap = state[16..].to_vec();
    let opening = raw[10..12].to_vec();
    b.left.push(tag(
        OUTPUT,
        [
            vec![id.clone(), n.clone()],
            instance.clone(),
            segment.clone(),
            wire.clone(),
            opening.clone(),
        ]
        .concat(),
    ));
    let mu = b
        .eq_table(&fields(&instance[..8]))
        .into_iter()
        .flat_map(|x| b.field(x))
        .collect();
    b.left.push(tag(
        keccak::LINK,
        [
            vec![id.clone(), C(0), n.clone()],
            opening.clone(),
            mu,
            segment,
            instance[8..].to_vec(),
            wire,
            vec![C(0), C(0)],
        ]
        .concat(),
    ));
    // The first χ layer checks the ordinary equality contraction itself.
    let projected = b.advice(24);
    b.left.push(tag(
        keccak::PROJECT,
        [vec![id.clone(), C(0)], projected].concat(),
    ));
    b.left.push(tag(
        CAP,
        [vec![id.clone(), C(0), n.clone()], cap.clone(), opening].concat(),
    ));
    b.finish(None, cap)
}
fn layer(mode: Backend, max_y: usize) -> Definition {
    let m = 1 + max_y - 4;
    let mut b = Builder::new(mode, 14, 9);
    let w = wires(0, 14);
    let ordinal = &w[0];
    let step = &w[1];
    let n = &w[2];
    b.right.push(tag(CAP, w.clone()));
    let sb = b.bits(step, 4);
    let sel = b.eq_table(&sb);
    b.zero(sum(&sel[11..]));
    let first = &sel[0];
    let active = power_flags(&mut b, n, max_y);
    let raw = b.advice(2 * (PRODUCT_BITS + 1 + 3 * m + 4 * 11 + 4));
    keccak::tape(&mut b, ordinal, step, &raw, true);
    let grind = b.advice(2);
    let v = raw.as_chunks::<2>().0;
    let mut cap = w[3..12].to_vec();
    let mut observations = Vec::new();
    for j in 0..PRODUCT_BITS {
        let prev = if j == 0 { &w[12..14] } else { &v[j - 1] };
        observations.push(select(&mut b, first, prev, &v[j]));
    }
    for block in observations[..44].chunks_exact(4) {
        cap = duplex(
            &mut b,
            &cap,
            block.iter().flat_map(|x| scalar(x)).collect(),
            None,
        )[16..]
            .to_vec();
    }
    let mut last = observations[44..].to_vec();
    last.push(v[46].to_vec());
    cap = duplex(
        &mut b,
        &cap,
        last.iter().flat_map(|x| scalar(x)).collect(),
        Some(first),
    )[16..]
        .to_vec();
    let mut tail = last[..3].iter().flat_map(|x| scalar(x)).collect::<Vec<_>>();
    tail.extend(nonce(&grind));
    let mut first_tail = nonce(&grind);
    first_tail.resize(16, C(0));
    let rate = select(&mut b, first, &first_tail, &tail);
    let state = duplex(&mut b, &cap, rate, None);
    zero_low(
        &mut b,
        &state[2],
        crate::transcript::grinding_bits((PRODUCT_BITS - 1) as u128) as usize,
    );
    b.same(&state[..2], &v[47]);
    cap = state[16..].to_vec();
    let (packs, tail) = v[48..].split_at(3 * m);
    let (wire, ops) = tail.split_at(4 * 11);
    for (j, c) in packs.chunks_exact(3).enumerate() {
        let live = (j != 0).then(|| &active[j + 3]);
        let state = duplex(&mut b, &cap, [scalar(&c[0]), scalar(&c[1])].concat(), live);
        if let Some(flag) = live {
            only_if(&mut b, flag, &state[..2], &c[2]);
        } else {
            b.same(&state[..2], &c[2]);
        }
        cap = state[16..].to_vec();
    }
    for c in wire.chunks_exact(4).chain(std::iter::once(ops)) {
        let state = duplex(
            &mut b,
            &cap,
            c[..3].iter().flat_map(|v| scalar(v)).collect(),
            None,
        );
        b.same(&state[..2], &c[3]);
        cap = state[16..].to_vec();
    }
    let next = b.base((0..11).fold(Expr::default(), |v, i| {
        v.add(&sel[i].clone().scale(E::new((i + 1) as u64, 0)))
    }));
    b.left.push(tag(
        CAP,
        [
            vec![ordinal.clone(), next, n.clone()],
            cap.clone(),
            vec![C(0), C(0)],
        ]
        .concat(),
    ));
    b.finish(None, cap)
}
pub(super) struct Prefix {
    #[cfg(feature = "prover")]
    identity: Option<Kernel>,
    #[cfg(feature = "prover")]
    open: Kernel,
    #[cfg(feature = "prover")]
    layer: Kernel,
    #[cfg(feature = "prover")]
    max_y: usize,
}
impl Prefix {
    pub fn build(p: &mut Assembly, max_y: usize) -> Self {
        assert_eq!(p.len(), OPEN);
        let mode = p.mode;
        let open = p.add(open(mode, max_y));
        let layer = p.add(layer(mode, max_y));
        let inout = wires(0, 25);
        // Inactive coordinates keep the nine capacity words and perform no permutation.
        let noop = Component {
            witness_words: 25,
            left: vec![],
            right: vec![[vec![C(0), C(IDENTITY as u64)], inout.clone(), inout].concat()],
            relation: Relation::FieldR1cs {
                rows: vec![std::array::from_fn(|_| FieldAffine::default())],
            },
        };
        let identity = if mode == Backend::Dsl {
            Some(p.add(Builder::new(mode, 25, 25).finish(Some(IDENTITY), wires(0, 25))))
        } else {
            p.raw(noop, Some((25, 25)));
            None
        };
        #[cfg(not(feature = "prover"))]
        let _ = (open, layer, identity);
        Self {
            #[cfg(feature = "prover")]
            identity,
            #[cfg(feature = "prover")]
            open,
            #[cfg(feature = "prover")]
            layer,
            #[cfg(feature = "prover")]
            max_y,
        }
    }
}
#[cfg(feature = "prover")]
impl Prefix {
    pub fn frames(
        &self,
        out: &mut [Vec<Vec<u64>>],
        ordinal: usize,
        key: crate::Digest,
        node: &super::NodeProof,
        trace: &crate::verifier::round_matrix::ChildTrace,
    ) -> crate::Result<([u64; 9], Vec<u64>)> {
        let n = trace.rounds[0].count as u64;
        let stack = usize::from(node.header.word_bits).max(leanvm_verifier::MIN_STACKED_LOG);
        let digest = node.header.digest(&node.statement).words();
        let args = [
            &[ordinal as u64][..],
            &key.words(),
            &[n, stack as u64],
            &digest,
        ]
        .concat();
        let mut advice = trace.read.scalars[..6]
            .iter()
            .flat_map(|x| [x.c0, x.c1])
            .collect::<Vec<_>>();
        let opening = advice[10..12].to_vec();
        for x in trace.rounds[0]
            .wire_messages
            .iter()
            .map(|m| m[3])
            .chain([trace.rounds[0].projection])
        {
            advice.extend([x.c0, x.c1]);
        }
        let call = |out: &mut [Vec<Vec<u64>>], id: usize, w: &[u64]| -> crate::Result<Vec<u64>> {
            if id == IDENTITY {
                if let Some(k) = &self.identity {
                    let (f, v) = k.run(w, &[], |_, _| unreachable!())?;
                    f.emit(id, out);
                    return Ok(v);
                }
                out[id].push(w.to_vec());
                Ok(w.to_vec())
            } else {
                super::permutation_frame(out, id, w)
            }
        };
        let (f, mut cap) = self.open.run(&args, &advice, |id, w| call(out, id, w))?;
        let ood = self.open.receipts(OOD, &f).pop().unwrap();
        f.emit(OPEN, out);
        for (i, round) in trace.rounds[..11].iter().enumerate() {
            let mut tape = keccak::native_tape(round, 1 + self.max_y - 4);
            tape.push(round.nonce);
            let a = tape.iter().flat_map(|v| [v.c0, v.c1]).collect::<Vec<_>>();
            let args = [
                &[ordinal as u64, i as u64, n][..],
                &cap,
                if i == 0 { &opening } else { &[0, 0][..] },
            ]
            .concat();
            let (f, c) = self.layer.run(&args, &a, |id, w| call(out, id, w))?;
            cap = c;
            f.emit(LAYER, out);
        }
        Ok((cap.try_into().expect("Keccak capacity"), ood))
    }
}
