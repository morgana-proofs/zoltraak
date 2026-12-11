//! A range cursor arrives at exactly one of singleton, child, and done. Each
//! nonterminal consumes at least one address. The second cursor numbers child
//! proofs, including when adjacent ranges contain equal public statements.
use crate::{literal_id, programs::xmss_dsl::circuit::{self as components, REGISTRY}};
use super::*;
use crate::compiler::{ComponentBuilder, WitnessPlan, Word};
use crate::description::{FieldAffine, Layer, Relation, Tuple};
use WordSource::{Constant as K, Witness as W};

pub(super) const ROOT: usize = 0;
pub(super) const SINGLE: usize = 1;
pub(super) const DONE: usize = 2;
pub(super) const CHILD: usize = components::REGISTRY.len();
pub(super) const PERM: usize = literal_id!(REGISTRY; components::keccak_f);
pub(super) const BASE: usize = CHILD + 1;
pub(super) const CURSOR: u64 = u64::from_le_bytes(*b"RCSspan1");
pub(super) const OUTPUT: u64 = u64::from_le_bytes(*b"RCSout01");
pub(super) const CHILD_INPUT: u64 = u64::from_le_bytes(*b"RCSchld1");

fn port(tag: u64, args: impl IntoIterator<Item = WordSource>) -> Tuple {
    std::iter::once(K(tag)).chain(args).collect()
}

fn native(words: u32, left: Vec<Tuple>, right: Vec<Tuple>) -> Component {
    Component {
        witness_words: words,
        left,
        right,
        relation: Relation::FieldR1cs {
            rows: vec![[
                FieldAffine::default(),
                FieldAffine::default(),
                FieldAffine::default(),
            ]],
        },
    }
}

fn uint(b: &mut ComponentBuilder, w: Word) {
    for i in 32..64 {
        b.assert_zero(w.bits().bit(i));
    }
}

fn cursor(first: WordSource, n: WordSource) -> Tuple {
    port(
        CURSOR,
        [W(0), first, n, W(3)].into_iter().chain((4..8).map(W)),
    )
}

#[cfg_attr(not(feature = "prover"), allow(dead_code))]
pub(super) enum Partition {
    Reference {
        single: WitnessPlan,
        child: WitnessPlan,
    },
    Dsl(Vec<crate::dsl::Kernel>),
}
pub(super) fn build(
    source: &mut Program,
    neutral_words: &[u64],
    backend: field::Backend,
) -> Result<Partition> {
    if backend == field::Backend::Dsl {
        return word_walk(source, neutral_words);
    }
    let words = neutral_words.len() as u32;
    // Entry registers N, the self domain and the externally exposed output.
    // The private child count connects the terminal cursor to the one fold.
    source.components[ROOT] = native(
        words + 1,
        vec![
            port(
                CURSOR,
                [W(0), K(0), K(0), W(words)]
                    .into_iter()
                    .chain((1..5).map(W)),
            ),
            port(OUTPUT, [W(words)].into_iter().chain((1..words).map(W))),
        ],
        vec![port(
            0,
            [K(ROOT as u64)].into_iter().chain((0..words).map(W)),
        )],
    );
    let mut b = ComponentBuilder::new(SINGLE as u32, 8);
    let start = Word(1);
    uint(&mut b, start);
    let next = b.increment(start.low32());
    let next = WordSource::Affine((0..32).map(|i| next.bit(i)).collect());
    b.call(literal_id!(REGISTRY; components::verify) as u32, &[start]); // verify_signature consumes the actual public row.
    let outgoing = cursor(next, W(2));
    let mut single = b.finish();
    single.component.left.push(outgoing);
    single.component.right[0] = port(CURSOR, (0..8).map(W));
    source.components[SINGLE] = single.component;
    // End and expected count appear twice in this receipt, enforcing equality.
    source.components[DONE] = native(
        6,
        vec![],
        vec![port(
            CURSOR,
            [W(0), W(0), W(1), W(1)].into_iter().chain((2..6).map(W)),
        )],
    );

    let mut b = ComponentBuilder::new(CHILD as u32, 9);
    // (N, start, child ordinal, total children, key[4], end)
    for i in [0, 1, 2, 8] {
        uint(&mut b, Word(i));
    }
    let one_past = b.increment(Word(1).low32());
    b.assert_order(one_past, Word(8).low32(), true);
    b.assert_order(Word(8).low32(), Word(0).low32(), false);
    // Each recursive proof is for fewer rows. This makes induction on N
    // well-founded even if an adversary chooses all of the range boundaries.
    let first_or_missing_end =
        (0..32).fold(crate::description::AffineBit::constant(false), |any, i| {
            let start = Word(1).bits().bit(i);
            let diff = Word(8).bits().bit(i).xor(Word(0).bits().bit(i));
            let a = b.product(any.clone(), start.clone());
            let any = b.linear(any.xor(start).xor(a));
            let c = b.product(any.clone(), diff.clone());
            b.linear(any.xor(diff).xor(c))
        });
    b.assert_zero(first_or_missing_end.xor(crate::description::AffineBit::constant(true)));
    let next = b.increment(Word(2).low32());
    let next = WordSource::Affine((0..32).map(|i| next.bit(i)).collect());
    let outgoing = cursor(W(8), next);
    let mut child = b.finish();
    child.component.right[0] = port(CURSOR, (0..8).map(W));
    child.component.left.extend([
        outgoing,
        port(
            CHILD_INPUT,
            [W(1), W(8), W(2)].into_iter().chain((4..8).map(W)),
        ),
    ]);
    source.components.push(child.component);

    // An empty child batch has exactly the canonical pair of known zero entries.
    source.components.push(Component {
        witness_words: 4,
        relation: Relation::R1cs {
            constraints: Layer::default(),
        },
        left: vec![],
        right: vec![port(
            OUTPUT,
            [K(0)]
                .into_iter()
                .chain((0..4).map(W))
                .chain(neutral_words[5..].iter().copied().map(K)),
        )],
    });
    Ok(Partition::Reference {
        single: single.witness,
        child: child.witness,
    })
}

fn word_walk(source: &mut Program, public: &[u64]) -> Result<Partition> {
    use crate::dsl::typed::{ComponentBuilder, Word as V, lower_with};

    // Every recursive child opens the root words and the Boolean Keccak tiles.
    let root = lower_with(public.len(), |b| {
        let k = V::constant;
        let w = b.input_word_vec(public.len());
        let [total] = b.advice_words("words", &[]);
        b.send_tagged(CURSOR, &[&w[0], &k(0), &k(0), &total, &w[1], &w[2], &w[3], &w[4]]);
        let output = std::iter::once(&total).chain(&w[1..]).collect::<Vec<_>>();
        b.send_tagged(OUTPUT, &output);
        b.receive(&[]);
    })?.word_frame();
    let single = lower_with(8, |b| {
        let k = V::constant;
        let w = b.input_words::<8>();
        let [n, start, ordinal, total, d0, d1, d2, d3] = w;
        b.receive_tagged(CURSOR, &w.each_ref());
        let [next] = b.add_words32([&start], [&k(1)]);
        b.call::<0>(&k(literal_id!(REGISTRY; components::verify) as u64), &[start]);
        b.send_tagged(CURSOR, &[&n, &next, &ordinal, &total, &d0, &d1, &d2, &d3]);
    })?;
    let done = lower_with(6, |b| {
        let [n, total, d0, d1, d2, d3] = b.input_words();
        b.receive_tagged(CURSOR, &[&n, &n, &total, &total, &d0, &d1, &d2, &d3]);
    })?;
    let child = lower_with(9, |b| {
        let k = V::constant;
        let w = b.input_words::<9>();
        let [n, start, ordinal, total, d0, d1, d2, d3, end] = w;
        b.receive_tagged(CURSOR, &[&n, &start, &ordinal, &total, &d0, &d1, &d2, &d3]);
        let [gap, tail, other] = b.advice_words("words", &[]);
        // end >= start + 2, end <= N, and at least one row is outside the child.
        let [two] = b.add_words32([&start], [&k(2)]);
        b.assert_word_sums([&two], [&gap], [&end], 32);
        b.assert_word_sums([&end], [&tail], [&n], 32);
        let [outside] = b.add_words32([&start], [&tail]);
        b.assert_word_sums([&other], [&k(1)], [&outside], 32);
        let [inc] = b.add_words32([&ordinal], [&k(1)]);
        b.send_tagged(CURSOR, &[&n, &end, &inc, &total, &d0, &d1, &d2, &d3]);
        b.send_tagged(CHILD_INPUT, &[&start, &end, &ordinal, &d0, &d1, &d2, &d3]);
    })?;
    let base = lower_with(4, |b| {
        let k = V::constant;
        let domain = b.input_words::<4>();
        let mut neutral = vec![k(0)];
        neutral.extend(domain);
        neutral.extend(public[5..].iter().copied().map(k));
        b.receive_tagged(OUTPUT, &neutral.iter().collect::<Vec<_>>());
    })?;
    let mut sig = vec![None; 4];
    sig[literal_id!(REGISTRY; components::verify)] = Some((1, 0));
    let defs = [(ROOT, root), (SINGLE, single), (DONE, done), (CHILD, child), (BASE, base)];
    let mut kernels = Vec::new();
    for (id, d) in defs {
        let c = d.compile(id as u32, &sig)?;
        if id < 3 {
            source.components[id] = c.component;
        } else {
            assert_eq!(source.components.len(), id);
            source.components.push(c.component);
        }
        kernels.push(c.kernel);
    }
    Ok(Partition::Dsl(kernels))
}

#[cfg(feature = "prover")]
impl Partition {
    fn word_frame(
        run: Option<field::RecursiveKernel>,
        k: &crate::dsl::Kernel,
        args: &[u64],
        advice: &[u64],
        out: &mut [Vec<Vec<u64>>],
    ) -> Result<()> {
        let run = run.ok_or(Error::Statement("recursive witness kernels are not attached"))?;
        let (frame, _) = field::run_compiled(run, k, args, advice, |request| match request {
            field::Request::Call(target, _) if target == literal_id!(REGISTRY; components::verify) => Ok(vec![]),
            _ => Err(Error::Statement("recursive partition request")),
        })?;
        out[k.component_id() as usize].push(frame);
        Ok(())
    }
    pub fn begin(
        &self,
        run: Option<field::RecursiveKernel>,
        out: &mut [Vec<Vec<u64>>],
        words: &[u64],
        n: u32,
        total: u64,
        key: Digest,
    ) -> Result<()> {
        let done = [&[u64::from(n), total][..], &key.words()].concat();
        match self {
            Self::Reference { .. } => {
                out[ROOT].push([words, &[total]].concat());
                out[DONE].push(done);
                if total == 0 {
                    out[BASE].push(key.words().to_vec());
                }
            }
            Self::Dsl(k) => {
                Self::word_frame(run, &k[0], words, &[total], out)?;
                Self::word_frame(run, &k[2], &done, &[], out)?;
                if total == 0 {
                    Self::word_frame(run, &k[4], &key.words(), &[], out)?;
                }
            }
        }
        Ok(())
    }
    pub fn visit(
        &self,
        run: Option<field::RecursiveKernel>,
        id: usize,
        args: &[u64],
        out: &mut [Vec<Vec<u64>>],
    ) -> Result<()> {
        match self {
            Self::Reference { single, child } => {
                let plan = if id == SINGLE { single } else { child };
                let mut row = plan.allocate(args);
                plan.complete(&mut row);
                out[id].push(row);
            }
            Self::Dsl(k) if id == SINGLE => Self::word_frame(run, &k[1], args, &[], out)?,
            Self::Dsl(k) => {
                let (n, start, end) = (args[0], args[1], args[8]);
                Self::word_frame(
                    run,
                    &k[3],
                    args,
                    &[end - start - 2, n - end, n - (end - start) - 1],
                    out,
                )?;
            }
        }
        Ok(())
    }
}
