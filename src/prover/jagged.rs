use super::padded::{PaddedPolynomial, Prefix};
use super::sumcheck::{Weight, prove_product};
use super::{ProverState, eq_index, native, native_point, scalar};
use crate::claims::{EvaluationClaim, LinearClaim};
use crate::description::Layout;
use crate::transcript::grinding_bits;
use crate::{Program, Statement};
use primitives::field::{F64, F128};

pub(crate) fn ring_switch(
    ps: &mut ProverState,
    layout: &Layout,
    claim: &crate::claims::SliceClaim,
) -> LinearClaim {
    ps.grind(leanvm_verifier::BATCH_GRINDING_BITS);
    let challenges = ps
        .sample_vec(16)
        .into_iter()
        .map(scalar)
        .collect::<Vec<_>>();
    crate::verifier::ring_switch::from_challenges(layout, claim, &challenges)
}

struct PrefixWeight(Prefix);
impl Weight for PrefixWeight {
    fn at(&self, index: usize) -> F128 {
        self.0.at(index)
    }
    fn bind(&mut self, r: F128) {
        self.0.bind(r);
    }
}

pub(crate) fn prove(
    ps: &mut ProverState,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    stack: &[F64],
    claims: &[LinearClaim],
) -> EvaluationClaim {
    ps.grind(grinding_bits(claims.len().saturating_sub(1) as u128));
    let claim = crate::verifier::jagged::combine(claims, scalar(ps.sample()));
    let mut weights = vec![F128::ZERO; layout.words];
    for (scale, point) in &claim.terms {
        let point = native_point(point);
        let (x, yz) = point.split_at(layout.x - 6);
        let (y, z) = yz.split_at(layout.y);
        let scale = native(*scale);
        for (c, component) in program.components.iter().enumerate() {
            let cw = scale * eq_index(z, c);
            let width = component.witness_words as usize;
            let row = (0..width).map(|j| eq_index(x, j)).collect::<Vec<_>>();
            for instance in 0..statement.counts[c] as usize {
                let w = cw * eq_index(y, instance);
                let start = layout.offsets[c] + width * instance;
                for j in 0..width {
                    weights[start + j] += w * row[j];
                }
            }
        }
    }
    let mut witness = PaddedPolynomial::prefix(
        layout.stack_log,
        stack[..layout.words]
            .iter()
            .copied()
            .map(F128::from)
            .collect(),
    );
    let mut weights = PrefixWeight(Prefix::new(&weights));
    let (point, value) = prove_product(ps, &mut witness, &mut weights);
    ps.add_scalar(value);
    EvaluationClaim {
        point: point.into_iter().map(scalar).collect(),
        value: scalar(value),
    }
}
