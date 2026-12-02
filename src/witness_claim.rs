//! Public linear functionals on the committed Boolean witness.

use crate::boolean::BooleanClaim;
use crate::description::ceil_log;
use std::ops::{Add, AddAssign, Mul};

pub trait LinearField:
    Copy + Default + Add<Output = Self> + AddAssign + Mul<Output = Self>
{
}
impl<F: Copy + Default + Add<Output = Self> + AddAssign + Mul<Output = Self>> LinearField for F {}

pub fn eq_index<F: LinearField>(point: &[F], index: usize, one: F) -> F {
    point.iter().enumerate().fold(one, |v, (b, &r)| {
        v * if index >> b & 1 == 1 { r } else { one + r }
    })
}

/// A power-of-two low table, an equality tail, and a scalar.
/// GKR uses at most sixteen low entries; block checks can use a full
/// component instance table to account for shifted and repeated rows.
/// Its multilinear extension is zero above the component's local instance extent.
#[derive(Clone, Debug)]
pub struct InstanceWeight<F> {
    pub head: Vec<F>,
    pub tail: Vec<F>,
    pub scale: F,
    pub shift: Option<InstanceShift>,
}

#[derive(Clone, Debug)]
pub struct InstanceShift {
    pub offset: usize,
    pub variables: usize,
}

impl<F: LinearField> InstanceWeight<F> {
    pub fn equality(point: &[F], one: F) -> Self {
        let low = point.len().min(4);
        Self {
            head: (0..1 << low)
                .map(|i| eq_index(&point[..low], i, one))
                .collect(),
            tail: point[low..].to_vec(),
            scale: one,
            shift: None,
        }
    }

    pub fn variables(&self) -> usize {
        self.head.len().ilog2() as usize
            + self.shift.as_ref().map_or(self.tail.len(), |s| s.variables)
    }

    pub fn evaluate(&self, point: &[F], one: F) -> F {
        let low = self.head.len().ilog2() as usize;
        let n = self.variables();
        let head = self
            .head
            .iter()
            .enumerate()
            .fold(F::default(), |s, (i, &v)| {
                s + v * eq_index(&point[..low], i, one)
            });
        let tail = if let Some(shift) = &self.shift {
            crate::shared_keccak::shifted_equality(&self.tail, &point[low..n], shift.offset, one)
        } else {
            self.tail
                .iter()
                .zip(&point[low..n])
                .fold(one, |s, (&p, &r)| s * (one + p + r))
        };
        self.scale * head * tail * eq_index(&point[n..], 0, one)
    }

    /// Value at a Boolean index, used without allocating the global padded domain.
    pub fn at(&self, index: usize, one: F) -> F {
        if index >= 1usize << self.variables() {
            return F::default();
        }
        let low = self.head.len().ilog2() as usize;
        let index_high = (index >> low) + self.shift.as_ref().map_or(0, |s| s.offset);
        if index_high >= 1usize << self.tail.len() {
            return F::default();
        }
        self.scale
            * self.head[index & (self.head.len() - 1)]
            * eq_index(&self.tail, index_high, one)
    }
}

#[derive(Clone, Debug)]
pub struct WitnessClaim<F> {
    pub value: F,
    pub weights: Vec<Vec<F>>,
    pub instances: Vec<InstanceWeight<F>>,
}

pub(crate) fn boolean_instances<F: LinearField>(
    mu: &[F; 16],
    point: &[F],
    counts: &[u32],
    present: impl Fn(usize) -> bool,
    one: F,
) -> Vec<InstanceWeight<F>> {
    let _span = crate::verifier::profile::span!("Verify multiclaim instance normalization");
    counts
        .iter()
        .enumerate()
        .map(|(c, &count)| {
            if !present(c) {
                return InstanceWeight {
                    head: vec![F::default()],
                    tail: Vec::new(),
                    scale: one,
                    shift: None,
                };
            }
            let vars = ceil_log(count as usize);
            let tail = vars.saturating_sub(4);
            InstanceWeight {
                head: mu[..1 << vars.min(4)].to_vec(),
                tail: point[..tail].to_vec(),
                scale: eq_index(&point[tail..], 0, one),
                shift: None,
            }
        })
        .collect()
}

impl<F: LinearField> WitnessClaim<F> {
    pub fn boolean(claim: BooleanClaim<F>, counts: &[u32], one: F) -> Self {
        let instances = boolean_instances(
            &claim.mu,
            &claim.point,
            counts,
            |c| !claim.weights[c].is_empty(),
            one,
        );
        Self {
            value: claim.value,
            weights: claim.weights,
            instances,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::E;
    use crate::transcript::{ONE, ZERO};

    #[test]
    fn local_instance_normalization_preserves_every_live_weight_and_extension() {
        let mu = std::array::from_fn(|i| E::new((i + 3) as u64, (7 * i + 1) as u64));
        let old = (0..10)
            .map(|i| E::new((11 * i + 5) as u64, (17 * i + 7) as u64))
            .collect::<Vec<_>>();
        let point = (0..14)
            .map(|i| E::new((23 * i + 13) as u64, (29 * i + 17) as u64))
            .collect::<Vec<_>>();
        for count in [0, 1, 3, 15, 16, 17, 32, 513] {
            let claim = WitnessClaim::boolean(
                BooleanClaim {
                    value: ZERO,
                    mu,
                    point: old.clone(),
                    weights: vec![vec![ONE]],
                },
                &[count],
                ONE,
            );
            let h = &claim.instances[0];
            let mut expected = ZERO;
            for i in 0..1usize << ceil_log(count as usize) {
                let old_weight = mu[i % 16] * eq_index(&old, i / 16, ONE);
                assert_eq!(h.at(i, ONE), old_weight, "count={count} index={i}");
                expected += old_weight * eq_index(&point, i, ONE);
            }
            assert_eq!(h.evaluate(&point, ONE), expected, "count={count}");
            assert_eq!(h.at(1 << h.variables(), ONE), ZERO);
            assert!(h.head.len() <= 16);
        }
    }
}
