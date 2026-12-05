//! A single quadratic sumcheck for all incoming claims. In the row rounds use
//! (A R_i) against L_i. At the common row point r, switch to the single
//! A^T eq_r against the sum of the updated column weights L_i(r) R_i.
mod axis;
mod matrix;
mod weights;
use self::{
    axis::{Product, Weight, WeightedVector},
    matrix::Matrix,
    weights::Functional,
};
use super::*;
use crate::verifier::{
    Accumulator, FoldChild, TemplateClaim,
    round_matrix::{MATRIX_BITS, WIRE_BITS},
};
pub(in crate::verifier) use matrix::FoldMatrices;

struct MatrixProduct<'a> {
    matrix: Matrix<'a>,
    product: Product<'a>,
    columns: Option<Vec<Weight>>,
    padding: F128,
}
impl<'a> MatrixProduct<'a> {
    fn new(matrix: Matrix<'a>, claims: Vec<Functional>) -> Self {
        let (vectors, columns) = claims
            .into_iter()
            .map(|f| {
                let rhs = matrix.columns().restrict(&f.column);
                (
                    WeightedVector {
                        values: matrix.apply(&rhs),
                        weights: f.rows,
                    },
                    f.column,
                )
            })
            .unzip();
        Self {
            matrix,
            product: Product::new(matrix.rows(), vectors),
            columns: Some(columns),
            padding: F128::ONE,
        }
    }
    fn value(&self) -> F128 {
        self.product.vectors[0].value()
    }
    fn message(&self) -> [F128; 3] {
        if self.product.done() {
            let v = &self.product.vectors[0];
            [
                self.padding * v.value() * v.weight(),
                F128::ZERO,
                F128::ZERO,
            ]
        } else {
            self.product.message()
        }
    }
    fn bind(&mut self, r: F128) {
        if self.product.done() {
            self.padding *= F128::ONE + r;
            return;
        }
        self.product.bind(r);
        if self.product.done()
            && let Some(mut weights) = self.columns.take()
        {
            for (w, row) in weights.iter_mut().zip(&self.product.vectors) {
                w.scale *= row.weight();
            }
            let rows = self.matrix.rows();
            let common = rows.restrict(&rows.equality(&self.product.point));
            let values = self.matrix.transpose(&common);
            self.product = Product::new(
                self.matrix.columns(),
                vec![WeightedVector { values, weights }],
            );
        }
    }
}
fn sumcheck(mut ps: ProverState, mut matrices: Vec<MatrixProduct<'_>>, rounds: usize) -> Proof {
    for _ in 0..rounds {
        let mut poly = [F128::ZERO; 3];
        for m in &matrices {
            let p = m.message();
            poly[0] += p[0];
            poly[2] += p[2];
        }
        ps.add_round_poly(&poly, false);
        let r = ps.sample();
        for m in &mut matrices {
            m.bind(r);
        }
    }
    for m in matrices {
        ps.add_scalar(m.value());
    }
    ps.into_proof()
}
impl Verifier {
    fn prepared_fold(&self) -> &FoldMatrices {
        self.fold_matrices.get_or_init(|| FoldMatrices::new(self))
    }
    pub fn prove_fold(&self, inherited: &[Accumulator], fresh: &[TemplateClaim]) -> Result<Proof> {
        let mut ps = ProverState::new(self.id.words(), self.fold_digest(inherited, fresh)?.words());
        let weights = ps.sample_vec(inherited.len() + fresh.len());
        let p = self.program();
        let matrix = self.prepared_fold().tensor(p, !fresh.is_empty());
        let terms = inherited
            .iter()
            .zip(&weights)
            .map(|(q, &w)| Functional::inherited(matrix, p, q, w))
            .chain(
                fresh
                    .iter()
                    .zip(&weights[inherited.len()..])
                    .map(|(q, &w)| Functional::fresh(matrix, p, q, w)),
            )
            .collect();
        Ok(sumcheck(
            ps,
            vec![MatrixProduct::new(matrix, terms)],
            p.tensor_dimension(),
        ))
    }
    pub fn prove_child_fold(&self, children: &[FoldChild]) -> Result<Proof> {
        let mut ps = ProverState::new(self.id.words(), self.node_fold_digest(children)?.words());
        let p = self.program();
        let prepared = self.prepared_fold();
        let t = prepared.tensor(p, true);
        let k = Matrix::Keccak(&prepared.wires);
        let mut tensor = Vec::new();
        let mut keccak = Vec::new();
        for child in children {
            let w = ps.sample_vec(child.arity());
            tensor.push(Functional::inherited(t, p, &child.inherited.tensor, w[0]));
            tensor.push(Functional::fresh(t, p, &child.fresh.tensor, w[1]));
            keccak.push(Functional::point(
                k,
                &child.inherited.keccak_point,
                WIRE_BITS,
                w[2],
            ));
            for (q, &weight) in child.fresh.keccak.iter().zip(&w[3..]) {
                keccak.push(Functional::round(k, q, weight));
            }
        }
        Ok(sumcheck(
            ps,
            vec![MatrixProduct::new(t, tensor), MatrixProduct::new(k, keccak)],
            p.tensor_dimension().max(MATRIX_BITS),
        ))
    }
}

#[cfg(test)]
mod tests;
