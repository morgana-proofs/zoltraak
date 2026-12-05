//! Admissible interval selectors and the compact-word to component copy matrix.
use super::shape::{Shape, View, offset};
use crate::{
    E,
    transcript::{ONE, eq_index, prefix_weight},
};

/// Multilinear extension of the polynomial-basis coefficient at bit index k.
/// The i-th factor selects between 1 and X^(2^i) in the base field.
pub(crate) const fn basis_power(i: usize) -> u64 {
    1u64 << (1 << i)
}
pub(super) fn word_basis(low: &[E]) -> E {
    debug_assert_eq!(low.len(), 6);
    low.iter().enumerate().fold(ONE, |w, (i, &r)| {
        w * (ONE + r * E::new(basis_power(i) ^ 1, 0))
    })
}
/// One equality tree per chunk. Its level for a suffix of length k starts at 2^k−1.
pub(super) struct Suffix {
    width: usize,
    chunk: usize,
    trees: Vec<Vec<E>>,
}
impl Suffix {
    pub(super) fn new(point: &[E], chunk: usize) -> Self {
        let chunk = chunk.min(12);
        let trees = point
            .chunks(chunk)
            .map(|coordinates| {
                let mut tree = Vec::with_capacity((2 << coordinates.len()) - 1);
                tree.push(ONE);
                for (i, &r) in coordinates.iter().rev().enumerate() {
                    let level = 1 << i;
                    for v in 0..level {
                        let p = tree[level - 1 + v];
                        let hi = if i == 0 { r } else { p * r };
                        tree.extend([p + hi, hi]);
                    }
                }
                tree
            })
            .collect();
        Self {
            width: point.len(),
            chunk,
            trees,
        }
    }
    pub(super) fn fixed(&self, offset: u64, free: usize) -> E {
        if free == self.width {
            return ONE;
        }
        let mut out = ONE;
        for j in free / self.chunk..self.trees.len() {
            let start = free.max(j * self.chunk);
            let end = self.width.min((j + 1) * self.chunk);
            let n = 1usize << (end - start);
            let v = ((offset >> start) as usize) & (n - 1);
            let factor = self.trees[j][n - 1 + v];
            if j == free / self.chunk {
                out = factor
            } else {
                out *= factor;
            }
        }
        out
    }
}
fn matched(a: &[E], b: &[E]) -> Vec<E> {
    let mut out = Vec::with_capacity(a.len().min(b.len()) + 1);
    out.push(ONE);
    for (&x, &y) in a.iter().zip(b) {
        out.push(*out.last().unwrap() * (ONE + x + y));
    }
    out
}
pub(super) struct LocalPoint {
    pub a: Vec<E>,
    pub y: Vec<E>,
    pub z: Vec<E>,
}
impl LocalPoint {
    pub fn from_rounds(mut p: Vec<E>, a: usize, y: usize) -> Self {
        let z = p.split_off(a + y);
        let y = p.split_off(a);
        Self { a: p, y, z }
    }
}
impl Shape<'_> {
    pub(super) fn support(&self, y: &[E], z: &[E]) -> E {
        let zz = Suffix::new(z, self.chunk());
        E::sum(
            self.statement
                .counts
                .iter()
                .enumerate()
                .filter(|(_, n)| **n != 0)
                .map(|(i, &n)| zz.fixed(i as u64, 0) * prefix_weight(y, n as usize)),
        )
    }
    #[cfg_attr(
        feature = "profile-verifier",
        tracing::instrument(name = "Evaluate tiling matrix", skip_all)
    )]
    pub(super) fn initial(&self, view: View, r: &LocalPoint, s: &[E]) -> E {
        let (x, y, z, src) = (
            Suffix::new(&r.a, self.chunk()),
            Suffix::new(&r.y, self.chunk()),
            Suffix::new(&r.z, self.chunk()),
            Suffix::new(s, self.chunk()),
        );
        let ey = matched(&r.y, s);
        let ex: Vec<_> = (0..ey.len()).map(|b| matched(&r.a, &s[b..])).collect();
        E::sum(
            self.header
                .tiles
                .iter()
                .filter(|t| t.view == view)
                .map(|t| {
                    let c = t.component as usize;
                    let (a, b) = (usize::from(t.local.free_bits), usize::from(t.instance_bits));
                    z.fixed(u64::from(t.component), 0)
                        * x.fixed(t.local.offset, a)
                        * y.fixed(offset(u64::from(self.statement.counts[c]), b), b)
                        * src.fixed(t.source_offset, a + b)
                        * ey[b]
                        * ex[b][a]
                }),
        )
    }
    pub(super) fn active_slots(&self, slot: &[E], y: &[E], z: &[E], side: usize) -> E {
        E::sum(
            self.program
                .components
                .iter()
                .zip(&self.statement.counts)
                .enumerate()
                .filter(|(_, (c, n))| c.slots[side] != 0 && **n != 0)
                .map(|(idx, (c, &n))| {
                    eq_index(z, idx)
                        * prefix_weight(y, n as usize)
                        * prefix_weight(slot, c.slots[side] as usize)
                }),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn point(n: usize, seed: u64) -> Vec<E> {
        (0..n)
            .map(|i| E::new((seed + i as u64) * 3129, seed * 671 + i as u64))
            .collect()
    }
    #[test]
    fn native_word_selector_interpolates_the_polynomial_basis() {
        let coefficients: Vec<_> = (0..64).map(|k| E::new(1u64 << k, 0)).collect();
        for r in [point(6, 13), point(6, 123)] {
            assert_eq!(
                word_basis(&r),
                crate::transcript::dot(&crate::transcript::eq_kernel(&r), &coefficients)
            );
        }
    }
    #[test]
    fn interval_levels_match_direct_equality() {
        for d in 0..=9 {
            let r = point(d, 7);
            for chunk in [1, 3, 8] {
                let tree = Suffix::new(&r, chunk);
                for h in 0..=d {
                    for start in (0..1 << d).step_by(1 << h) {
                        assert_eq!(tree.fixed(start as u64, h), eq_index(&r[h..], start >> h));
                    }
                }
            }
        }
    }
}
