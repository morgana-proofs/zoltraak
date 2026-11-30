//! One internal Keccak batch, with original component boundaries and instance coordinates.

use crate::boolean::active_weight;
use crate::description::{ceil_log, instance_blocks};
use crate::gkr_layout::GkrLayer;
use crate::witness_claim::{InstanceShift, InstanceWeight, LinearField, eq_index};

#[derive(Clone, Debug)]
pub struct Member {
    pub component: usize,
    /// Offset in sixteen-instance packs.
    pub start: usize,
    pub count: usize,
}

#[derive(Clone, Debug)]
pub struct SharedKeccak {
    pub members: Vec<Member>,
    pub packs: usize,
    pub layers: Vec<GkrLayer>,
    pub depth: usize,
}

/// MLE of the relation destination = offset + source, with overflow rejected.
/// This is the two-carry-state specialization of the jagged addition program.
pub(crate) fn shifted_equality<F: LinearField>(
    destination: &[F],
    source: &[F],
    offset: usize,
    one: F,
) -> F {
    let bits = destination
        .len()
        .max(source.len())
        .max(ceil_log(offset + 1));
    let mut carries = [one, F::default()];
    for bit in 0..bits {
        let mut next = [F::default(); 2];
        for (carry, &weight) in carries.iter().enumerate() {
            for input in 0..=usize::from(bit < source.len()) {
                let sum = input + ((offset >> bit) & 1) + carry;
                let output = sum & 1;
                if bit >= destination.len() && output != 0 {
                    continue;
                }
                let a = source
                    .get(bit)
                    .map_or(one, |&r| if input == 0 { one + r } else { r });
                let b = destination
                    .get(bit)
                    .map_or(one, |&r| if output == 0 { one + r } else { r });
                next[sum >> 1] += weight * a * b;
            }
        }
        carries = next;
    }
    carries[0]
}

pub(crate) fn shifted_prefix<F: LinearField>(
    destination: &[F],
    source: &[F],
    offset: usize,
    count: usize,
    one: F,
) -> F {
    instance_blocks(count).fold(F::default(), |sum, block| {
        sum + eq_index(
            &source[block.variables..],
            block.start >> block.variables,
            one,
        ) * shifted_equality(
            destination,
            &source[..block.variables],
            offset + block.start,
            one,
        )
    })
}

impl SharedKeccak {
    pub(crate) fn new(ids: &[usize], counts: &[u32], original: &[GkrLayer]) -> Option<Self> {
        let mut packs = 0;
        let members = ids
            .iter()
            .filter(|&&c| counts[c] != 0)
            .map(|&component| {
                let member = Member {
                    component,
                    start: packs,
                    count: counts[component] as usize,
                };
                packs += member.count.div_ceil(16);
                member
            })
            .collect::<Vec<_>>();
        if members.len() < 2 {
            return None;
        }
        let mut layers = original.to_vec();
        let depth = layers.len();
        let first = members[0].component;
        for layer in &mut layers[..depth - 1] {
            layer
                .components
                .retain(|&c| c == first || !members.iter().any(|m| m.component == c));
            layer.z = ceil_log(layer.components.len());
            layer.y = (4 + ceil_log(packs)).max(
                layer
                    .components
                    .iter()
                    .filter(|&&c| c != first)
                    .map(|&c| ceil_log(counts[c] as usize))
                    .max()
                    .unwrap_or(0),
            );
        }
        Some(Self {
            members,
            packs,
            layers,
            depth,
        })
    }

    pub fn first(&self) -> usize {
        self.members[0].component
    }
    pub fn variables(&self) -> usize {
        ceil_log(self.packs)
    }
    pub fn instances(&self) -> usize {
        16 * self.packs
    }
    pub fn contains(&self, component: usize) -> bool {
        self.members.iter().any(|m| m.component == component)
    }
    pub fn components(&self) -> impl Iterator<Item = usize> + '_ {
        self.members.iter().map(|m| m.component)
    }
    pub(crate) fn member(&self, component: usize) -> Option<&Member> {
        self.members.iter().find(|m| m.component == component)
    }
    pub(crate) fn pooled_layer(&self, layer: usize) -> bool {
        layer + 1 < self.depth
    }

    pub fn sumcheck_rounds(&self) -> usize {
        self.variables()
            + self
                .layers
                .iter()
                .map(|s| s.y.saturating_sub(4) + s.x + s.z)
                .sum::<usize>()
    }

    pub(crate) fn join_weight<F: LinearField>(
        &self,
        source: &[F],
        scales: &[F],
        destination: &[F],
        one: F,
    ) -> F {
        self.members.iter().fold(F::default(), |v, m| {
            v + scales[m.component]
                * shifted_prefix(destination, source, m.start, m.count.div_ceil(16), one)
        })
    }

    pub(crate) fn active_member<F: LinearField>(
        &self,
        member: &Member,
        mu: &[F; 16],
        point: &[F],
        one: F,
    ) -> F {
        let mut head = [F::default(); 16];
        head[0] = one;
        let prefix = |n| active_weight(&head, point, 16 * n, one);
        let whole = member.count / 16;
        let sum = mu.iter().copied().fold(F::default(), |a, b| a + b);
        let partial = mu[..member.count % 16]
            .iter()
            .copied()
            .fold(F::default(), |a, b| a + b);
        sum * (prefix(member.start + whole) + prefix(member.start))
            + partial * eq_index(point, member.start + whole, one)
    }

    pub(crate) fn active_weight<F: LinearField>(&self, mu: &[F; 16], point: &[F], one: F) -> F {
        self.members.iter().fold(F::default(), |v, m| {
            v + self.active_member(m, mu, point, one)
        })
    }

    pub(crate) fn instance_weight<F: LinearField>(
        &self,
        member: &Member,
        mu: &[F; 16],
        point: &[F],
        one: F,
    ) -> InstanceWeight<F> {
        let vars = ceil_log(member.count);
        InstanceWeight {
            head: mu[..1 << vars.min(4)].to_vec(),
            tail: point.to_vec(),
            scale: one,
            shift: Some(InstanceShift {
                offset: member.start,
                variables: vars.saturating_sub(4),
            }),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::E;
    use crate::transcript::{ONE, ZERO};

    #[test]
    fn shifted_addition_matches_dense_mles_with_unequal_domains_and_overflow() {
        let p = (0..7)
            .map(|i| E::new(7 * i + 3, 11 * i + 5))
            .collect::<Vec<_>>();
        let q = (0..7)
            .map(|i| E::new(17 * i + 13, 23 * i + 19))
            .collect::<Vec<_>>();
        for a in 0..6 {
            for b in 0..6 {
                for offset in [0, 1, 3, 15, 31, 64] {
                    let mut expected = ZERO;
                    for i in 0..1usize << b {
                        if offset + i < 1usize << a {
                            expected +=
                                eq_index(&q[..b], i, ONE) * eq_index(&p[..a], offset + i, ONE);
                        }
                    }
                    assert_eq!(
                        shifted_equality(&p[..a], &q[..b], offset, ONE),
                        expected,
                        "{a}/{b}/{offset}"
                    );
                }
            }
        }
    }

    #[test]
    fn joins_masks_and_shifted_input_weights_match_every_live_instance() {
        let mu = std::array::from_fn(|i| E::new(7 * i as u64 + 3, 11 * i as u64 + 5));
        let scale = [E::new(13, 17), E::new(19, 23)];
        for counts in [
            [1u32, 1],
            [15, 17],
            [170, 16],
            [511, 2],
            [513, 257],
            [1360, 128],
        ] {
            let layers = vec![
                GkrLayer {
                    x: 11,
                    y: ceil_log(*counts.iter().max().unwrap() as usize),
                    z: 1,
                    components: vec![0, 1]
                };
                24
            ];
            let pool = SharedKeccak::new(&[0, 1], &counts, &layers).unwrap();
            let point = (0..pool.variables() + 3)
                .map(|i| E::new(29 * i as u64 + 31, 37 * i as u64 + 41))
                .collect::<Vec<_>>();
            let source = (0..layers[23].y.saturating_sub(4) + 2)
                .map(|i| E::new(43 * i as u64 + 47, 53 * i as u64 + 59))
                .collect::<Vec<_>>();
            let mut join = ZERO;
            let mut active = ZERO;
            for m in &pool.members {
                for q in 0..m.count.div_ceil(16) {
                    join += scale[m.component]
                        * eq_index(&source, q, ONE)
                        * eq_index(&point, m.start + q, ONE);
                }
                for i in 0..m.count {
                    active += mu[i % 16] * eq_index(&point, m.start + i / 16, ONE);
                }
                let w = pool.instance_weight(m, &mu, &point, ONE);
                let query = (0..w.variables() + 2)
                    .map(|i| E::new(61 * i as u64 + 67, 71 * i as u64 + 73))
                    .collect::<Vec<_>>();
                let expected = (0..1usize << w.variables())
                    .map(|i| {
                        let value = mu[i % 16] * eq_index(&point, m.start + i / 16, ONE);
                        assert_eq!(w.at(i, ONE), value);
                        value * eq_index(&query, i, ONE)
                    })
                    .fold(ZERO, |a, b| a + b);
                assert_eq!(w.evaluate(&query, ONE), expected, "{counts:?}");
            }
            assert_eq!(
                pool.join_weight(&source, &scale, &point, ONE),
                join,
                "{counts:?}"
            );
            assert_eq!(pool.active_weight(&mu, &point, ONE), active, "{counts:?}");
        }
    }
}
