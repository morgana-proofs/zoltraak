//! Common 23-round core, with a single coordinate reconciliation at its output.

use super::witness::PackedCircuit;
use super::{Claim, NativeQuadraticLayer, QuadraticLayerProver, Scratch};
use crate::gkr_layout::SharedKeccak;
use crate::prover::sumcheck::{Weight, prove_product};
use crate::prover::{
    ProverState,
    bit_linear::BitProjection,
    padded::{PaddedPolynomial, Prefix},
};
use primitives::field::F128;
use primitives::multilinear::eq_table;
use std::{cell::RefCell, rc::Rc, sync::Arc};

pub(crate) struct Core {
    pub source: Arc<PackedCircuit>,
    pub input_bytes: usize,
    pub components: usize,
    scratch: Rc<RefCell<Scratch>>,
}

impl Core {
    pub fn new(source: Arc<PackedCircuit>, input_bytes: usize, components: usize) -> Self {
        let scratch = Rc::new(RefCell::new(Scratch::new(
            source.max_pool_width(),
            2 * source.written(),
        )));
        Self {
            source,
            input_bytes,
            components,
            scratch,
        }
    }
    pub fn layer(&self, index: usize) -> Box<dyn QuadraticLayerProver> {
        Box::new(NativeQuadraticLayer::new(
            self.source.clone(),
            index,
            self.scratch.clone(),
        ))
    }
    pub(crate) fn transpose(
        &self,
        index: usize,
        wire: &[F128],
        scale: [F128; 3],
    ) -> (Vec<F128>, F128) {
        self.source.transpose(index, wire, scale)
    }
    pub fn join(
        &self,
        ps: &mut ProverState,
        layout: &SharedKeccak,
        claim: Claim,
        scales: &[F128],
        weights: Vec<F128>,
    ) -> Claim {
        let _span = tracing::info_span!("Shared Keccak join").entered();
        let rows = self.source.snapshot_rows();
        let inputs = rows.iter().map(|r| r.as_slice()).collect::<Vec<_>>();
        let projected = BitProjection::new(&weights).apply(&inputs);
        let values = projected
            .as_chunks::<16>()
            .0
            .iter()
            .map(|pack| pack.iter().zip(&claim.mu).map(|(&v, &m)| v * m).sum())
            .collect();
        let eq = eq_table(&claim.point);
        let mut factors = vec![F128::ZERO; layout.packs];
        for member in &layout.members {
            for (out, &e) in factors[member.start..member.start + member.count.div_ceil(16)]
                .iter_mut()
                .zip(&eq)
            {
                *out = scales[member.component] * e;
            }
        }
        let mut values = PaddedPolynomial::prefix(layout.variables(), values);
        let mut factors = DenseWeight(Prefix::from_vec(factors));
        let (point, value) = prove_product(ps, &mut values, &mut factors);
        ps.add_scalar(value);
        let mut rows = vec![Vec::new(); claim.weights.len()];
        rows[layout.first()] = weights;
        Claim {
            value,
            point,
            mu: claim.mu,
            weights: rows,
        }
    }
}

struct DenseWeight(Prefix);
impl Weight for DenseWeight {
    fn at(&self, i: usize) -> F128 {
        self.0.at(i)
    }
    fn fill(&self, start: usize, out: &mut [F128]) {
        self.0.fill(start, out)
    }
    fn bind(&mut self, r: F128) {
        self.0.bind(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gkr_layout::GkrLayer;
    use crate::prover::scalar;
    use crate::transcript::{ONE, ProofTranscript};
    use crate::{Digest, E};

    #[test]
    fn join_binds_the_separate_coordinates_component_scales_and_every_message() {
        let layers = vec![
            GkrLayer {
                x: 11,
                y: 8,
                z: 1,
                components: vec![0, 1]
            };
            24
        ];
        let shared = SharedKeccak::new(&[0, 1], &[170, 16], &layers).unwrap();
        let point = (0..4)
            .map(|i| F128::new(71 * i + 3, 73 * i + 5))
            .collect::<Vec<_>>();
        let scales = [F128::new(79, 83), F128::new(89, 97)];
        let f = (0..shared.packs)
            .map(|i| F128::new(103 * i as u64 + 5, 109 * i as u64 + 7))
            .collect::<Vec<_>>();
        let eq = eq_table(&point);
        let mut g = vec![F128::ZERO; shared.packs];
        for member in &shared.members {
            for (q, out) in g[member.start..member.start + member.count.div_ceil(16)]
                .iter_mut()
                .enumerate()
            {
                *out = scales[member.component] * eq[q];
            }
        }
        let value = f.iter().zip(&g).map(|(&a, &b)| a * b).sum();
        let mut f = PaddedPolynomial::prefix(shared.variables(), f);
        let mut g = DenseWeight(Prefix::from_vec(g));
        let mut writer = ProverState::from_label(b"shared-join");
        let (expected_point, expected_value) = prove_product(&mut writer, &mut f, &mut g);
        writer.add_scalar(expected_value);
        let proof = writer.into_proof();
        let claim = crate::boolean::BooleanClaim {
            value: scalar(value),
            mu: [ONE; 16],
            point: point.into_iter().map(scalar).collect(),
            weights: vec![vec![]; 2],
        };
        let scales = scales.map(scalar);
        let check = |proof: &crate::Proof,
                     shared: &SharedKeccak,
                     claim: crate::boolean::BooleanClaim<E>,
                     scales: &[E]| {
            let mut reader = ProofTranscript::new(
                proof,
                Digest(keccak256::hash(b"shared-join")),
                Digest([0; 32]),
                true,
            );
            let out = crate::verifier::gkr::join_shared(
                &mut reader,
                shared,
                claim,
                scales,
                vec![ONE; 1600],
            )?;
            reader.finish()?;
            Ok::<_, crate::Error>(out)
        };
        let out = check(&proof, &shared, claim.clone(), &scales).unwrap();
        assert_eq!(
            out.point,
            expected_point.into_iter().map(scalar).collect::<Vec<_>>()
        );
        assert_eq!(out.value, scalar(expected_value));
        for i in 0..proof.stream.len() {
            let mut forged = proof.clone();
            forged.stream[i] += ONE;
            assert!(
                check(&forged, &shared, claim.clone(), &scales).is_err(),
                "scalar {i}"
            );
        }
        let mut wrong = shared.clone();
        wrong.members[1].start += 1;
        assert!(check(&proof, &wrong, claim.clone(), &scales).is_err());
        let mut wrong = scales;
        wrong[1] += ONE;
        assert!(check(&proof, &shared, claim.clone(), &wrong).is_err());
        let mut wrong = claim;
        wrong.point[0] += ONE;
        assert!(check(&proof, &shared, wrong, &scales).is_err());
    }
}
