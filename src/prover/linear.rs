use super::padded::{PaddedPolynomial, Prefix};
use super::sumcheck::{Weight, prove_product};
use super::{Execution, ProverState, native, native_point, scalar};
use crate::claims::{EvaluationClaim, LinearClaim};
use crate::description::Layout;
use crate::verifier::linear::Form;
use crate::verifier::product::SelectionClaims;
use crate::{Program, Statement};
use primitives::field::F128;

struct FormWeight {
    rows: Vec<Prefix>,
    instances: Vec<Prefix>,
    components: Option<Prefix>,
    x: usize,
    y: usize,
    round: usize,
}
impl FormWeight {
    fn new(form: &Form, x: usize, y: usize) -> Self {
        let rows = form
            .rows
            .iter()
            .map(|r| Prefix::new(&r.iter().copied().map(native).collect::<Vec<_>>()))
            .collect::<Vec<_>>();
        // Each local instance table has an implicit zero suffix in the common y domain.
        // Binding the existing Prefix is exactly the multilinear equality fold.
        let instances = form
            .instance
            .iter()
            .map(|p| Prefix::new(&primitives::multilinear::eq_table(&native_point(p))))
            .collect::<Vec<_>>();
        let components = (x + y == 0).then(|| {
            Prefix::new(
                &rows
                    .iter()
                    .zip(&instances)
                    .map(|(row, instance)| row.at(0) * instance.at(0))
                    .collect::<Vec<_>>(),
            )
        });
        Self {
            rows,
            instances,
            components,
            x,
            y,
            round: 0,
        }
    }
}
impl Weight for FormWeight {
    fn at(&self, index: usize) -> F128 {
        if self.round < self.x + self.y {
            let xr = self.x.saturating_sub(self.round);
            let yr = self.y - self.round.saturating_sub(self.x);
            let x = index & ((1 << xr) - 1);
            let y = (index >> xr) & ((1 << yr) - 1);
            let c = index >> (xr + yr);
            self.rows
                .get(c)
                .map_or(F128::ZERO, |row| row.at(x) * self.instances[c].at(y))
        } else {
            self.components.as_ref().unwrap().at(index)
        }
    }
    fn bind(&mut self, r: F128) {
        if self.round < self.x {
            for row in &mut self.rows {
                row.bind(r);
            }
        } else if self.round < self.x + self.y {
            for instance in &mut self.instances {
                instance.bind(r);
            }
        } else {
            self.components.as_mut().unwrap().bind(r);
        }
        if self.round + 1 == self.x + self.y {
            self.components = Some(Prefix::new(
                &self
                    .rows
                    .iter()
                    .zip(&self.instances)
                    .map(|(row, instance)| row.at(0) * instance.at(0))
                    .collect::<Vec<_>>(),
            ));
        }
        self.round += 1;
    }
}

fn prove_form(
    ps: &mut ProverState,
    layout: &Layout,
    execution: &mut Execution,
    form: &Form,
    x: usize,
) -> EvaluationClaim {
    let mut pieces = Vec::new();
    for (c, state) in execution.components.iter_mut().enumerate() {
        for (i, witness) in state.instances.iter_mut().enumerate() {
            let values = witness.words().iter().copied().map(F128::from).collect();
            pieces.push((((c << layout.y) + i) << x, values));
        }
    }
    let mut f = PaddedPolynomial::new(x + layout.y + layout.z, pieces);
    let mut weight = FormWeight::new(form, x, layout.y);
    let (point, value) = prove_product(ps, &mut f, &mut weight);
    ps.add_scalar(value);
    EvaluationClaim {
        point: point.into_iter().map(scalar).collect(),
        value: scalar(value),
    }
}

pub(crate) fn prove_selection(
    ps: &mut ProverState,
    program: &Program,
    statement: &Statement,
    layout: &Layout,
    execution: &mut Execution,
    claims: &SelectionClaims,
) -> LinearClaim {
    let lambda = scalar(ps.sample());
    let mut form = crate::verifier::linear::selection_form(program, layout, claims, lambda);
    form.value += crate::verifier::linear::selection_constants(
        program,
        &statement.counts,
        layout,
        claims,
        lambda,
    );
    let result = prove_form(ps, layout, execution, &form, layout.x - 6);
    LinearClaim {
        terms: vec![(crate::transcript::ONE, result.point)],
        value: result.value,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn component_local_instance_weights_match_the_public_form_after_every_fold() {
        let boolean = |i: usize, n: usize| {
            (0..n)
                .map(|b| crate::E::new(((i >> b) & 1) as u64, 0))
                .collect::<Vec<_>>()
        };
        for x in [0, 2] {
            for y in [0, 1, 3] {
                let z = 2;
                let form = Form {
                    rows: (0..3)
                        .map(|c| {
                            (0..(c + 1).min(1 << x))
                                .map(|i| crate::E::new((7 * c + i + 3) as u64, (i + 1) as u64))
                                .collect()
                        })
                        .collect(),
                    instance: (0..3)
                        .map(|c| {
                            (0..c.min(y))
                                .map(|i| crate::E::new((11 * c + i + 5) as u64, 17))
                                .collect()
                        })
                        .collect(),
                    value: crate::transcript::ZERO,
                };
                let mut weight = FormWeight::new(&form, x, y);
                let mut dense = (0..1 << (x + y + z))
                    .map(|i| {
                        native(form.evaluate(
                            &boolean(i & ((1 << x) - 1), x),
                            &boolean((i >> x) & ((1 << y) - 1), y),
                            &boolean(i >> (x + y), z),
                        ))
                    })
                    .collect::<Vec<_>>();
                for round in 0..x + y + z {
                    for (i, &expected) in dense.iter().enumerate() {
                        assert_eq!(
                            weight.at(i),
                            expected,
                            "x={x} y={y} round={round} index={i}"
                        );
                    }
                    let r = F128::new((31 + round) as u64, 7);
                    weight.bind(r);
                    dense = dense
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .map(|pair| primitives::multilinear::interp(pair[0], pair[1], r))
                        .collect();
                }
                assert_eq!(weight.at(0), dense[0]);
            }
        }
    }
}
