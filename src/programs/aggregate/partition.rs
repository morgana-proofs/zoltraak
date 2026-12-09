//! A range cursor arrives at exactly one of singleton, child, and done. Each
//! nonterminal consumes at least one address. The second cursor numbers child
//! proofs, including when adjacent ranges contain equal public statements.
use crate::{literal_id, programs::xmss_dsl::circuit::{self as components, REGISTRY}};
use super::*;

pub(super) const ROOT: usize = 0;
pub(super) const SINGLE: usize = 1;
pub(super) const DONE: usize = 2;
pub(super) const CHILD: usize = components::REGISTRY.len();
pub(super) const PERM: usize = literal_id!(REGISTRY; components::keccak_f);
pub(super) const BASE: usize = CHILD + 1;
pub(super) const CURSOR: u64 = u64::from_le_bytes(*b"RCSspan1");
pub(super) const OUTPUT: u64 = u64::from_le_bytes(*b"RCSout01");
pub(super) const CHILD_INPUT: u64 = u64::from_le_bytes(*b"RCSchld1");

pub(super) struct Partition(pub Vec<crate::dsl::Kernel>);

pub(super) fn build(source: &mut Program, public: &[u64]) -> Result<Partition> {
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
    Ok(Partition(kernels))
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
        let run = run.ok_or(Error::must_not_happen(crate::ErrorPath::Aggregation, "recursive witness kernels are not attached"))?;
        let (frame, _) = field::run_compiled(run, k, args, advice, |request| match request {
            field::Request::Call(target, _) if target == literal_id!(REGISTRY; components::verify) => Ok(vec![]),
            _ => Err(Error::must_not_happen(crate::ErrorPath::Aggregation, "recursive partition request")),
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
        Self::word_frame(run, &self.0[0], words, &[total], out)?;
        Self::word_frame(run, &self.0[2], &done, &[], out)?;
        if total == 0 {
            Self::word_frame(run, &self.0[4], &key.words(), &[], out)?;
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
        if id == SINGLE {
            Self::word_frame(run, &self.0[1], args, &[], out)?;
        } else {
            let (n, start, end) = (args[0], args[1], args[8]);
            Self::word_frame(
                run,
                &self.0[3],
                args,
                &[end - start - 2, n - end, n - (end - start) - 1],
                out,
            )?;
        }
        Ok(())
    }
}
