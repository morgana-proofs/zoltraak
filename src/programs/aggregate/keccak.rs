//! χ GKR inside the parent. The twelve checked layers exchange native-field
//! claims on a typed port. Each publishes one contraction of the same fixed
//! θ/ρ/π matrix for the fold. The following layer checks its use at that wire.
#[cfg(feature = "prover")]
use super::field::Kernel;
use super::field::{Assembly, Backend, Definition};
use super::{
    child,
    field::{Builder, Expr, fields, packed as pack, wires},
    fold,
};
use crate::verifier::{accumulation::FOLD_RECORD, round_matrix::image};
use crate::{E, description::WordSource, transcript::ONE};
use WordSource::Constant as C;
use leanvm_verifier::keccak::{EMBED_BITS, PRODUCT_BITS, RMFE_EMBED, RMFE_PROJECT, along};
const ROUND: usize = child::END;
const BASE: usize = ROUND + 1;
pub(super) const END: usize = BASE + 1;
pub(super) const RUN: u64 = u64::from_le_bytes(*b"RCSchi01");
pub(super) const LINK: u64 = u64::from_le_bytes(*b"RCSchi02");
pub(super) const PROJECT: u64 = u64::from_le_bytes(*b"RCSchi03");
pub(super) const TAPE: u64 = u64::from_le_bytes(*b"RCSchi04");
pub(super) const ENDPOINT: u64 = u64::from_le_bytes(*b"RCSchi05");

fn tagged(tag: u64, v: Vec<WordSource>) -> Vec<WordSource> {
    [vec![C(tag)], v].concat()
}
fn sum<'a>(vs: impl IntoIterator<Item = &'a Expr>) -> Expr {
    vs.into_iter().fold(Expr::default(), |v, x| v.add(x))
}
fn scalar(b: &mut Builder) -> Expr {
    Expr::pair(&b.advice(2))
}
pub(super) fn poly(b: &mut Builder, v: &[Expr], x: &Expr) -> Expr {
    v.iter()
        .rev()
        .fold(Expr::default(), |a, c| b.mul(a, x.clone()).add(c))
}
fn masked(pt: &[Expr], mask: u64) -> Expr {
    sum(pt
        .iter()
        .enumerate()
        .filter_map(|(j, x)| (mask >> j & 1 != 0).then_some(x)))
}
fn or(b: &mut Builder, a: Expr, c: Expr) -> Expr {
    a.clone().add(&c).add(&b.mul(a, c))
}
pub(super) fn larger_than_pow2(b: &mut Builder, bits: &[Expr], i: usize) -> Expr {
    let high = bits[i + 1..]
        .iter()
        .cloned()
        .fold(Expr::default(), |a, c| or(b, a, c));
    let low = bits[..i]
        .iter()
        .cloned()
        .fold(Expr::default(), |a, c| or(b, a, c));
    let eq = b.mul(bits[i].clone(), low);
    or(b, high, eq)
}
pub(super) fn prefix(b: &mut Builder, bits: &[Expr], r: &[Expr]) -> Expr {
    assert_eq!(bits.len(), r.len() + 1);
    let mut v = Expr::default();
    for (bit, t) in bits.iter().zip(r) {
        let lo = t.clone().plus_one();
        let masked = b.mul(bit.clone(), v.clone().add(&lo));
        v = b.mul(lo, v).add(&masked);
        v = Expr::pair(&b.field(v));
    }
    let full = b.mul(bits[r.len()].clone(), v.clone().plus_one());
    v.add(&full)
}
fn active(b: &mut Builder, n: &[Expr], mu: &[Expr], high: &[Expr]) -> Expr {
    let whole = prefix(b, &n[4..], high);
    let full = b.mul(sum(mu), whole);
    let tail_eq = b.eq_table(&n[..4]);
    let partial = (1..16)
        .map(|j| b.mul(tail_eq[j].clone(), sum(&mu[..j])))
        .collect::<Vec<_>>();
    let eq = b.eq(high, &n[4..n.len() - 1]);
    let last = b.product([eq, n.last().unwrap().clone().plus_one(), sum(&partial)]);
    full.add(&last)
}
fn chi_lanes(b: &mut Builder, lanes: &[Expr], beta: &Expr) -> Vec<Expr> {
    (0..25)
        .map(|i| {
            let rot = b
                .mul(beta.clone(), lanes[along(64 * i, 3) / 64].clone())
                .add(&lanes[along(64 * i, 4) / 64]);
            b.mul(beta.clone(), rot).add(&lanes[i])
        })
        .collect()
}
fn iota(b: &mut Builder, step: &[Expr], old: &[Expr], beta: &Expr, half: &Expr) -> Expr {
    let bits = b.eq_table(&old[..6]);
    let lanes = b.eq_table(&old[6..]);
    let chi = chi_lanes(b, &lanes, beta);
    let mut terms = vec![];
    // All Keccak constants live on the same seven input bits of lane zero.
    for j in [0, 1, 3, 7, 15, 31, 63] {
        let rc = |offset| {
            sum((0..12)
                .filter(|&i| keccak256::RC[11usize - i + offset] >> j & 1u64 != 0)
                .map(|i| &step[i]))
        };
        let lo = rc(0usize);
        let mix = b.mul(half.clone(), lo.clone().add(&rc(12usize))).add(&lo);
        let direct = b.mul(lanes[0].clone(), bits[j].clone());
        let pulled = image(j)
            .into_iter()
            .map(|v| b.mul(chi[v / 64].clone(), bits[v % 64].clone()))
            .collect::<Vec<_>>();
        let pulled = sum(&pulled);
        let selected = b.mul(step[0].clone(), direct.add(&pulled)).add(&pulled);
        terms.push(b.mul(mix, selected));
    }
    sum(&terms)
}
fn ordinary_wire(b: &mut Builder, a: &[Expr], x: &[Expr]) -> Expr {
    let lo = b.eq(&a[..6], &x[..6]);
    let a = b.eq_table(&a[6..]);
    let x = b.eq_table(&x[6..]);
    let high = b.dot(&a[..25], &x[..25]);
    b.mul(lo, high)
}
pub(super) fn embed(b: &mut Builder, xi: &Expr) -> Vec<Expr> {
    let mut powers = vec![Expr::lit(ONE)];
    for i in 1..EMBED_BITS {
        powers.push(b.mul(powers[i - 1].clone(), xi.clone()));
    }
    RMFE_EMBED
        .iter()
        .map(|&mask| masked(&powers, mask as u64))
        .collect()
}
// Each chunk is supplied by the child proof's shared Fiat–Shamir schedule,
// including challenges shared with the ordinary constraints in the base round.
pub(super) fn tape(
    b: &mut Builder,
    child: &WordSource,
    step: &WordSource,
    data: &[WordSource],
    supply: bool,
) {
    for (i, item) in data.chunks(16).enumerate() {
        let side = if supply { &mut b.left } else { &mut b.right };
        side.push(tagged(
            TAPE,
            [
                vec![child.clone(), step.clone(), C(i as u64)],
                item.to_vec(),
            ]
            .concat(),
        ));
    }
}
struct State {
    value: Expr,
    mu: Vec<Expr>,
    pack: Vec<Expr>,
    wire: Vec<Expr>,
    beta: Expr,
}
fn input(b: &mut Builder, w: &[WordSource], m: usize) -> State {
    let raw = b.advice(2 * (1 + 16 + m + 11 + 1));
    b.right
        .push(tagged(LINK, [w.to_vec(), raw.clone()].concat()));
    let all = fields(&raw);
    let (mu, tail) = all[1..].split_at(16);
    let (pack, tail) = tail.split_at(m);
    State {
        value: all[0].clone(),
        mu: mu.to_vec(),
        pack: pack.to_vec(),
        wire: tail[..11].to_vec(),
        beta: tail[11].clone(),
    }
}
fn round(mode: Backend, max_y: usize) -> Definition {
    let m = 1 + max_y - 4;
    let mut b = Builder::new(mode, 3, 0);
    let w = wires(0, 3); // child,step,count
    b.right.push(tagged(RUN, w[..2].to_vec()));
    let idx = b.bits(&w[1], 4);
    let selectors = b.eq_table(&idx);
    b.zero(sum(&selectors[12..]));
    let next_step = b.base(sum(&(0..12)
        .map(|i| selectors[i].clone().scale(E::new((i + 1) as u64, 0)))
        .collect::<Vec<_>>()));
    let rec = b.base(sum(&(0..12)
        .map(|i| selectors[i].clone().scale(E::new((i + 3) as u64, 0)))
        .collect::<Vec<_>>()));
    let nb = b.bits(&w[2], max_y + 1);
    let old = input(&mut b, &w, m);
    let raw = b.advice(2 * (PRODUCT_BITS + 1 + 3 * m + 4 * 11 + 4));
    tape(&mut b, &w[0], &w[1], &raw, false);
    let data = fields(&raw);
    let (coeff, tail) = data.split_at(PRODUCT_BITS);
    let xi = &tail[0];
    let (packed, tail) = tail[1..].split_at(3 * m);
    let (wired, uvw) = tail.split_at(4 * 11);
    let [u, v, z, beta] = uvw else { unreachable!() };
    let projected = (0..PRODUCT_BITS)
        .map(|i| {
            sum((0..16)
                .filter(|&j| RMFE_PROJECT[j] >> i & 1 != 0)
                .map(|j| &old.mu[j]))
        })
        .collect::<Vec<_>>();
    let pc = b.dot(&projected, coeff);
    let pop = active(&mut b, &nb, &old.mu, &old.pack[1..]);
    let rc = iota(&mut b, &selectors, &old.wire, &old.beta, &old.pack[0]);
    let adjust = b.mul(pop, rc);
    b.zero(old.value.add(&pc).add(&adjust));
    let mu = embed(&mut b, xi);
    let k = sum(&mu);
    let mut value = poly(&mut b, coeff, xi);
    let mut pack_point = vec![];
    for (j, co) in packed.chunks_exact(3).enumerate() {
        let (a, c, r) = (&co[0], &co[1], &co[2]);
        let constant = b.mul(old.pack[j].clone(), a.clone().add(c)).add(&value);
        value = poly(&mut b, &[constant, a.clone(), c.clone()], r);
        pack_point.push(r.clone());
        // A missing high coordinate is represented by a zero message and zero
        // challenge, which carries value through this expression unchanged.
        if j != 0 {
            let disabled = larger_than_pow2(&mut b, &nb, j + 3).plus_one();
            for x in co {
                let v = b.mul(disabled.clone(), x.clone());
                b.zero(v);
            }
        }
    }
    let mut local = vec![];
    for co in wired.chunks_exact(4) {
        let lin = value.add(&co[1]).add(&co[2]);
        value = poly(
            &mut b,
            &[co[0].clone(), lin, co[1].clone(), co[2].clone()],
            &co[3],
        );
        local.push(co[3].clone());
    }
    let proj = scalar(&mut b);
    let local_words = pack(&mut b, &local);
    let proj_words = b.field(proj.clone());
    b.right.push(tagged(
        PROJECT,
        [w[..2].to_vec(), local_words.clone(), proj_words].concat(),
    ));
    let eq = ordinary_wire(&mut b, &old.wire, &local);
    let first = b.mul(selectors[0].clone(), eq.add(&proj));
    b.zero(first);
    let ka = b.mul(k.clone(), u.clone());
    let bc = b.mul(k.add(v), z.clone());
    let terminal = b.mul(proj, ka.add(&bc));
    b.zero(value.add(&terminal));
    let bz = b.mul(beta.clone(), z.clone()).add(v);
    let merged = b.mul(beta.clone(), bz).add(u);
    let mut output = b.field(merged);
    output.extend(pack(&mut b, &mu));
    output.extend(pack(&mut b, &pack_point));
    output.extend(local_words.clone());
    output.extend(b.field(beta.clone()));
    b.left.push(tagged(
        LINK,
        [vec![w[0].clone(), next_step.clone(), w[2].clone()], output].concat(),
    ));
    // The next local point and contraction are nondeterministic. The successor
    // consumes precisely these words and the fold uses this same record.
    let look = b.advice(24);
    b.left.push(tagged(
        PROJECT,
        [vec![w[0].clone(), next_step], look.clone()].concat(),
    ));
    let beta = b.field(beta.clone());
    let digest = b.hash(&[vec![C(FOLD_RECORD), C(3), C(24)], local_words, beta, look].concat());
    b.left.push(tagged(
        fold::RECORD,
        [vec![w[0].clone(), rec], digest].concat(),
    ));
    b.finish(None, vec![])
}
fn base(mode: Backend, max_y: usize) -> Definition {
    let mut b = Builder::new(mode, 3, 0);
    let w = wires(0, 3);
    b.same(&w[1..2], &[C(12)]);
    b.right.push(tagged(RUN, w[..2].to_vec()));
    let nb = b.bits(&w[2], max_y + 1);
    let old = input(&mut b, &w, 1 + max_y - 4);
    let raw = b.advice(2 * (3 * 15 + 1));
    tape(&mut b, &w[0], &w[1], &raw, false);
    let fields = fields(&raw);
    let opening = fields.last().unwrap();
    let mut v = old.value;
    let mut p = vec![];
    for (j, co) in fields[..45].chunks_exact(3).enumerate() {
        let next = poly(
            &mut b,
            &[co[0].clone(), v.clone().add(&co[1]), co[1].clone()],
            &co[2],
        );
        if j < 4 {
            let live = larger_than_pow2(&mut b, &nb, j);
            let diff = b.mul(live, next.add(&v));
            v = v.add(&diff);
        } else {
            v = next;
        }
        p.push(co[2].clone());
    }
    let proj = scalar(&mut b);
    let wire = pack(&mut b, &p[4..]);
    let proj_words = b.field(proj.clone());
    b.right.push(tagged(
        PROJECT,
        [w[..2].to_vec(), wire.clone(), proj_words].concat(),
    ));
    let low = b.eq_table(&p[..4]);
    let dot = b.dot(&old.mu, &low);
    let term = b.product([dot, proj, opening.clone()]);
    b.zero(v.add(&term));
    let mut data = vec![w[0].clone(), w[2].clone()];
    data.extend(pack(&mut b, &p[..4]));
    data.extend(pack(&mut b, &old.pack));
    data.extend(wire);
    data.extend(b.field(opening.clone()));
    b.left.push(tagged(ENDPOINT, data));
    b.finish(None, vec![])
}
pub(super) struct Layers {
    #[cfg(feature = "prover")]
    round: Kernel,
    #[cfg(feature = "prover")]
    base: Kernel,
    #[cfg(feature = "prover")]
    max_y: usize,
}
impl Layers {
    pub fn build(p: &mut Assembly, max_y: usize) -> Self {
        assert_eq!(p.len(), ROUND);
        let mode = p.mode;
        let round = p.add(round(mode, max_y));
        let base = p.add(base(mode, max_y));
        #[cfg(not(feature = "prover"))]
        let _ = (round, base);
        Self {
            #[cfg(feature = "prover")]
            round,
            #[cfg(feature = "prover")]
            base,
            #[cfg(feature = "prover")]
            max_y,
        }
    }
}

#[cfg(feature = "prover")]
pub(super) fn native_tape(round: &crate::verifier::round_matrix::ChiTrace, m: usize) -> Vec<E> {
    use crate::transcript::ZERO;
    let mut co = round.pack_messages.clone();
    co.resize(m, [ZERO; 3]);
    [
        &round.coeff[..],
        &[round.xi],
        co.as_flattened(),
        round.wire_messages.as_flattened(),
        &round.operands,
        &[round.beta],
    ]
    .concat()
}
#[cfg(feature = "prover")]
impl Layers {
    pub(super) fn frames(
        &self,
        out: &mut [Vec<Vec<u64>>],
        ordinal: usize,
        t: &crate::verifier::round_matrix::ChildTrace,
        claims: &[crate::verifier::RoundMatrixClaim],
    ) -> crate::Result<()> {
        use crate::{Error, transcript::ZERO};
        let Some(end) = &t.endpoint else {
            return Err(Error::Statement("child lacks Keccak endpoint"));
        };
        if t.rounds.len() != 12 || claims.len() != 12 {
            return Err(Error::Statement("child Keccak layer count"));
        }
        let m = 1 + self.max_y - 4;
        let state = |v: E, mu: &[E], p: &[E], w: &[E], beta: E| {
            let mut point = p.to_vec();
            point.resize(m, ZERO);
            [&[v][..], mu, &point, w, &[beta]].concat()
        };
        let words = |v: &[E]| v.iter().flat_map(|x| [x.c0, x.c1]).collect::<Vec<_>>();
        for (i, (round, record)) in t.rounds.iter().zip(claims).enumerate() {
            let raw = native_tape(round, m);
            let mut a = state(
                round.value,
                &round.mu,
                &round.pack,
                &round.old_wire,
                round.old_beta.unwrap_or(ZERO),
            );
            a.extend(raw);
            a.push(round.projection);
            a.extend(record.input);
            a.push(record.value);
            let (f, _) = self.round.run(
                &[ordinal as u64, i as u64, round.count as u64],
                &words(&a),
                |id, args| super::permutation_frame(out, id, args),
            )?;
            f.emit(ROUND, out);
        }
        let n = t.rounds[0].count;
        let lo = end.messages.len() - 11;
        let mut messages = end.messages[..lo].to_vec();
        messages.resize(4, [ZERO; 3]);
        messages.extend_from_slice(&end.messages[lo..]);
        let mut a = state(end.value, &end.mu, &end.pack, &end.wire, end.beta);
        a.extend_from_slice(messages.as_flattened());
        a.extend([end.opening, claims[11].value]);
        let (f, _) = self.base.run(
            &[ordinal as u64, 12, n as u64],
            &words(&a),
            |_, _| unreachable!(),
        )?;
        f.emit(BASE, out);
        Ok(())
    }
}
