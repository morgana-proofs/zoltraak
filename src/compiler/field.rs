//! Affine forms over the challenge field with packed base-field inputs.
use crate::{
    E,
    description::{FieldAffine, WordSource},
    transcript::{ONE, ZERO},
};
use WordSource::{Constant as C, Witness as W};

pub(crate) fn limbs(x: E) -> [u64; 2] {
    [x.c0, x.c1]
}

#[derive(Clone, Default)]
pub(crate) struct Expr(pub(crate) FieldAffine);
impl Expr {
    pub fn lit(x: E) -> Self {
        Self(FieldAffine {
            constant: limbs(x),
            terms: vec![],
        })
    }
    pub fn word(w: &WordSource) -> Self {
        match *w {
            C(v) => Self::lit(E::new(v, 0)),
            W(i) => Self(FieldAffine {
                constant: [0; 2],
                terms: vec![(i, [1, 0])],
            }),
            _ => unreachable!("native field port"),
        }
    }
    pub fn pair(words: &[WordSource]) -> Self {
        assert_eq!(words.len(), 2);
        Self::word(&words[0]).add(&Self::word(&words[1]).scale(E::new(0, 1)))
    }
    pub fn add(mut self, other: &Self) -> Self {
        self.0.constant[0] ^= other.0.constant[0];
        self.0.constant[1] ^= other.0.constant[1];
        let disjoint = self
            .0
            .terms
            .last()
            .zip(other.0.terms.first())
            .is_none_or(|(a, b)| a.0 < b.0);
        self.0.terms.extend_from_slice(&other.0.terms);
        if !disjoint {
            // Keep affine forms canonical. Adding a disabled or enabled
            // branch often cancels two copies of the previous round claim.
            self.0.terms.sort_unstable_by_key(|v| v.0);
            let mut n = 0;
            for i in 0..self.0.terms.len() {
                let (wire, c) = self.0.terms[i];
                if n > 0 && self.0.terms[n - 1].0 == wire {
                    let prev = &mut self.0.terms[n - 1].1;
                    prev[0] ^= c[0];
                    prev[1] ^= c[1];
                    if *prev == [0, 0] {
                        n -= 1;
                    }
                } else {
                    self.0.terms[n] = (wire, c);
                    n += 1;
                }
            }
            self.0.terms.truncate(n);
        }
        self
    }
    pub fn scale(mut self, by: E) -> Self {
        if by == ZERO {
            return Self::default();
        }
        let times = |[a, b]: [u64; 2]| limbs(E::new(a, b) * by);
        self.0.constant = times(self.0.constant);
        for (_, v) in &mut self.0.terms {
            *v = times(*v);
        }
        self
    }
    pub fn plus_one(self) -> Self {
        self.add(&Self::lit(ONE))
    }
    #[cfg(feature = "prover")]
    pub(crate) fn eval(&self, frame: &[u64]) -> E {
        let [a, b] = self.0.constant;
        self.0.terms.iter().fold(E::new(a, b), |acc, &(i, [c, d])| {
            acc + E::new(c, d) * E::new(frame[i as usize], 0)
        })
    }
}
