//! Count-aware grouping of identical relations, using the upstream union PIOP.
//! All instance coordinates remain row coordinates. Undeclared rows are zero.
use super::checks::{self, Input, Layout, Shape, Transpose};
use crate::{
    challenger::Challenger,
    field::F128,
    lincheck::LincheckCircuit,
    proof::{BooleanPiopProof, ZClaim},
};
use std::collections::BTreeMap;

/// Original component and its coordinates in the grouped virtual witness.
#[derive(Clone, Debug)]
pub struct Part {
    pub component: usize,
    pub group: usize,
    pub offset: usize,
    pub k_log: usize,
    pub first: usize,
    pub count: usize,
}
struct Group {
    shape: Shape,
    count: usize,
    members: Vec<(usize, usize)>,
}
pub struct GroupedLayout {
    inner: Layout,
    groups: Vec<Group>,
    shapes: Vec<Shape>,
    counts: Vec<usize>,
}
impl GroupedLayout {
    /// Equal IDs assert identical complete relations, publicly bound by caller.
    pub fn new(shapes: &[Shape], counts: &[usize], ids: &[usize]) -> Result<Self, &'static str> {
        if shapes.is_empty() || shapes.len() != counts.len() || shapes.len() != ids.len() {
            return Err("grouped checks geometry");
        }
        let mut ids_seen = BTreeMap::new();
        let mut groups: Vec<Group> = Vec::new();
        for (c, (&shape, &count)) in shapes.iter().zip(counts).enumerate() {
            if count == 0 {
                continue;
            }
            let index = *ids_seen.entry(ids[c]).or_insert_with(|| {
                groups.push(Group {
                    shape,
                    count: 0,
                    members: Vec::new(),
                });
                groups.len() - 1
            });
            let group = &mut groups[index];
            if group.shape.bits != shape.bits || group.shape.constant != shape.constant {
                return Err("grouped checks shapes");
            }
            group.members.push((c, group.count));
            group.count = group
                .count
                .checked_add(count)
                .ok_or("grouped checks count")?;
        }
        let inner = Layout::new(
            &groups.iter().map(|g| g.shape).collect::<Vec<_>>(),
            &groups.iter().map(|g| g.count).collect::<Vec<_>>(),
        )?;
        Ok(Self {
            inner,
            groups,
            shapes: shapes.to_vec(),
            counts: counts.to_vec(),
        })
    }
    pub fn rows(&self) -> usize {
        1 << self.inner.instance_log()
    }
    pub fn m(&self) -> usize {
        self.inner.m()
    }
    pub fn proof_limit(&self) -> u64 {
        self.inner.proof_limit()
    }
    pub fn parts(&self) -> impl Iterator<Item = Part> + '_ {
        self.inner.slots().flat_map(move |(group, slot)| {
            let g = &self.groups[group];
            g.members.iter().map(move |&(c, first)| Part {
                component: c,
                group,
                offset: slot.offset / self.rows(),
                k_log: g.shape.bits.next_power_of_two().max(128).ilog2() as usize,
                first,
                count: self.counts[c],
            })
        })
    }
    fn bind<Ch: Challenger>(&self, ch: &mut Ch) {
        ch.observe_label(b"flock-grouped-checks-v1");
        for g in &self.groups {
            ch.observe_f128(F128::new(g.members.len() as u64, g.count as u64));
            for &(c, first) in &g.members {
                ch.observe_f128(F128::new(c as u64, first as u64));
            }
        }
    }
    fn valid(&self, circuits: &[&dyn LincheckCircuit]) -> bool {
        circuits.len() == self.shapes.len()
            && circuits.iter().zip(&self.shapes).all(|(c, s)| {
                s.bits > 0
                    && s.bits.is_multiple_of(64)
                    && c.n_cols() == s.bits.next_power_of_two().max(128)
                    && c.const_pin_col() == Some(s.constant)
            })
    }
    pub fn prove<Ch: Challenger>(
        &self,
        inputs: &[Input<'_>],
        transpose: Transpose,
        ch: &mut Ch,
    ) -> Result<(BooleanPiopProof, [ZClaim; 2], Vec<Vec<u8>>), &'static str> {
        self.prove_inner(inputs, transpose, false, ch)
            .map(|(p, c, s, _)| (p, c, s))
    }
    pub fn prove_capture<Ch: Challenger>(
        &self,
        inputs: &[Input<'_>],
        transpose: Transpose,
        ch: &mut Ch,
    ) -> Result<(BooleanPiopProof, [ZClaim; 2], Vec<Vec<u8>>, [[F128; 64]; 2]), &'static str> {
        self.prove_inner(inputs, transpose, true, ch)
            .map(|(p, c, s, v)| (p, c, s, v.expect("captured slices")))
    }
    fn prove_inner<Ch: Challenger>(
        &self,
        inputs: &[Input<'_>],
        transpose: Transpose,
        capture: bool,
        ch: &mut Ch,
    ) -> Result<
        (
            BooleanPiopProof,
            [ZClaim; 2],
            Vec<Vec<u8>>,
            Option<[[F128; 64]; 2]>,
        ),
        &'static str,
    > {
        let circuits = inputs.iter().map(|i| i.circuit).collect::<Vec<_>>();
        if !self.valid(&circuits)
            || inputs
                .iter()
                .zip(&self.counts)
                .any(|(i, &n)| i.rows.len() != n)
        {
            return Err("grouped checks inputs");
        }
        self.bind(ch);
        let packing = tracing::info_span!("Flock group packing").entered();
        let capacity = self.rows();
        let mut z = vec![F128::ZERO; 1 << (self.m() - 7)];
        let mut a = vec![F128::ZERO; z.len()];
        let mut b = vec![F128::ZERO; z.len()];
        let mut stripes = Vec::new();
        for (index, slot) in self.inner.slots() {
            let g = &self.groups[index];
            let k = g.shape.bits.next_power_of_two().max(128);
            let rows = g
                .members
                .iter()
                .flat_map(|&(c, _)| inputs[c].rows.iter())
                .collect::<Vec<_>>();
            if rows.iter().any(|r| {
                [r.z.len(), r.a.len(), r.b.len()]
                    .into_iter()
                    .any(|n| n != g.shape.bits / 64)
            }) {
                return Err("grouped checks row length");
            }
            let mut stripe = vec![0u8; capacity * k / 8];
            let pairs = (g.shape.bits / 64).div_ceil(2);
            for low in (0..g.count).step_by(8) {
                for tile in (0..pairs).step_by(8) {
                    for pair in tile..(tile + 8).min(pairs) {
                        let mut lo = [0u8; 64];
                        let mut hi = lo;
                        for lane in 0..8 {
                            if let Some(row) = rows.get(low + lane) {
                                let at = slot.offset / 128 + pair * capacity + low + lane;
                                let value = |v: &[u64]| {
                                    F128::new(
                                        v[2 * pair],
                                        v.get(2 * pair + 1).copied().unwrap_or(0),
                                    )
                                };
                                z[at] = F128::new(
                                    row.z[2 * pair],
                                    row.z.get(2 * pair + 1).copied().unwrap_or(0),
                                );
                                a[at] = value(row.a);
                                b[at] = value(row.b);
                                lo[8 * lane..8 * lane + 8].copy_from_slice(&z[at].lo.to_le_bytes());
                                hi[8 * lane..8 * lane + 8].copy_from_slice(&z[at].hi.to_le_bytes());
                            }
                        }
                        let dst = &mut stripe[(low / 8) * k + 128 * pair..][..128];
                        transpose(&lo, (&mut dst[..64]).try_into().unwrap());
                        transpose(&hi, (&mut dst[64..]).try_into().unwrap());
                    }
                }
            }
            stripes.push(stripe);
        }
        // prove_prepared expects circuits in group-index order, while stripes
        // follow the registry's decreasing-width order.
        let group_circuits = self
            .groups
            .iter()
            .map(|g| circuits[g.members[0].0])
            .collect::<Vec<_>>();
        drop(packing);
        let (proof, claims, stripes, slices) = if capture {
            let (p, c, s, v) =
                checks::prove_prepared_capture(&self.inner, &group_circuits, z, a, b, stripes, ch)?;
            (p, c, s, Some(v))
        } else {
            let (p, c, s) =
                checks::prove_prepared(&self.inner, &group_circuits, z, a, b, stripes, ch)?;
            (p, c, s, None)
        };
        let mut by_group: Vec<Vec<u8>> = (0..self.groups.len()).map(|_| Vec::new()).collect();
        for ((group, _), stripe) in self.inner.slots().zip(stripes) {
            by_group[group] = stripe;
        }
        Ok((proof, claims, by_group, slices))
    }
    pub fn verify<Ch: Challenger>(
        &self,
        circuits: &[&dyn LincheckCircuit],
        proof: &BooleanPiopProof,
        ch: &mut Ch,
    ) -> Result<[ZClaim; 2], &'static str> {
        if !self.valid(circuits) {
            return Err("grouped checks circuits");
        }
        self.bind(ch);
        let grouped = self
            .groups
            .iter()
            .map(|g| circuits[g.members[0].0])
            .collect::<Vec<_>>();
        checks::verify(&self.inner, &grouped, proof, ch)
    }
}

#[cfg(test)]
mod capture_tests {
    use super::*;
    use crate::challenger::FsChallenger;
    use crate::checks::Row;
    struct Identity;
    impl LincheckCircuit for Identity {
        fn n_cols(&self) -> usize {
            128
        }
        fn const_pin_col(&self) -> Option<usize> {
            Some(127)
        }
        fn fold_alpha_batched(&self, alpha: F128, weights: &[F128]) -> Vec<F128> {
            let mut out = weights.iter().map(|&w| alpha * w).collect::<Vec<_>>();
            out[127] += weights.iter().copied().fold(F128::ZERO, |a, b| a + b);
            out
        }
    }
    #[test]
    fn captured_slices_match_independent_live_bit_scan() {
        let shapes = [Shape {
            bits: 128,
            constant: 127,
        }; 3];
        let counts = [3, 5, 65];
        let layout = GroupedLayout::new(&shapes, &counts, &[0, 0, 0]).unwrap();
        let data = counts.map(|n| {
            (0..n)
                .map(|i| {
                    [
                        (i as u64 + 3).wrapping_mul(0x9e3779b97f4a7c15),
                        (i as u64 + 7).wrapping_mul(0x123456789abcdef) | 1 << 63,
                    ]
                })
                .collect::<Vec<_>>()
        });
        let ones = [u64::MAX; 2];
        let rows = data
            .iter()
            .map(|d| {
                d.iter()
                    .map(|w| Row {
                        z: w.as_slice().into(),
                        a: w,
                        b: &ones,
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let inputs = rows
            .iter()
            .map(|r| Input {
                rows: r,
                circuit: &Identity,
            })
            .collect::<Vec<_>>();
        let transpose = |x: &[u8; 64], out: &mut [u8; 64]| {
            out.fill(0);
            for r in 0..8 {
                for b in 0..64 {
                    out[b] |= ((x[8 * r + b / 8] >> (b % 8)) & 1) << r;
                }
            }
        };
        let ch = || FsChallenger::new(b"grouped-capture");
        let (p, claims, _, slices) = layout.prove_capture(&inputs, transpose, &mut ch()).unwrap();
        let (old, old_claims, _) = layout.prove(&inputs, transpose, &mut ch()).unwrap();
        assert_eq!(
            bincode::serialize(&p).unwrap(),
            bincode::serialize(&old).unwrap()
        );
        assert_eq!(claims, old_claims);
        for (claim, slices) in claims.iter().zip(slices) {
            let suffix = claim
                .point
                .x_inner_rest
                .iter()
                .chain(&claim.point.x_outer)
                .copied()
                .collect::<Vec<_>>();
            let mut expected = [F128::ZERO; 64];
            for part in layout.parts() {
                for (i, w) in data[part.component].iter().enumerate() {
                    for (word, &w) in w.iter().enumerate() {
                        let addr =
                            ((part.offset / 128 + word / 2) * layout.rows() + part.first + i) * 2
                                + word % 2;
                        let scale = suffix.iter().enumerate().fold(F128::ONE, |v, (b, &r)| {
                            v * if addr >> b & 1 == 1 { r } else { F128::ONE + r }
                        });
                        for b in 0..64 {
                            if w >> b & 1 == 1 {
                                expected[b] += scale;
                            }
                        }
                    }
                }
            }
            assert_eq!(slices, expected);
            assert_eq!(
                slices
                    .iter()
                    .zip(claim.point.z_skip.weights(6))
                    .fold(F128::ZERO, |a, (&v, w)| a + v * w),
                claim.value
            );
        }
    }
}
