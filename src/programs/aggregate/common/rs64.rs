//! The RS64 message has values on L and implicit zeroes on S. Both
//! interpolation bases use the same challenge drawn after that message.
use super::{Builder, Cursor, E, Expr, ONE, grinding_bits};
use crate::verifier::rs64::{MESSAGE, PRODUCT_DEGREE, bytes};

pub(super) fn read(b: &mut Builder, cur: &mut Cursor) -> (Vec<Expr>, Expr) {
    let values = (0..MESSAGE).map(|_| cur.read(b)).collect::<Vec<_>>();
    let z = cur.sample(b, grinding_bits(PRODUCT_DEGREE));
    interpolate(b, &z, &values)
}

fn interpolate(b: &mut Builder, z: &Expr, values: &[Expr]) -> (Vec<Expr>, Expr) {
    let nodes = &bytes()[..2 * MESSAGE];
    let factors: Vec<_> = nodes
        .iter()
        .map(|&x| z.clone().add(&Expr::lit(E::new(x, 0))))
        .collect();

    // A prefix at i contains the factors strictly before i. In particular,
    // each L prefix already contains every factor from S.
    let mut weights = vec![Expr::lit(ONE)];
    for x in &factors[..factors.len() - 1] {
        weights.push(b.mul(weights.last().unwrap().clone(), x.clone()));
    }
    // Multiply by the factors strictly after i, stopping at the end of S
    // for instance weights and at the end of S union L for message weights.
    // Each domain is an additive subspace, so the Lagrange denominator is
    // the product of its nonzero elements. Only this constant is inverted.
    // Omitting the i-th factor directly also works when z is a node.
    for first in [0, MESSAGE] {
        let end = first + MESSAGE;
        let denominator = nodes[1..end].iter().fold(ONE, |a, &x| a * E::new(x, 0));
        let mut suffix = Expr::lit(denominator.inv());
        for i in (first..end).rev() {
            weights[i] = b.mul(weights[i].clone(), suffix.clone());
            if i > first {
                suffix = b.mul(suffix, factors[i].clone());
            }
        }
    }
    let bit = b.dot(&weights[MESSAGE..], values);
    weights.truncate(MESSAGE);
    (weights, bit)
}

#[cfg(all(test, feature = "prover"))]
#[test]
fn recursive_interpolation_matches_native_at_nodes_and_off_domain() {
    use super::{fields, packed, wires};
    use crate::{dsl::Stage, verifier::rs64};

    let words = 2 * (MESSAGE + 1);
    let mut b = Builder::new(words, words);
    let args = fields(&wires(0, words));
    let (mut mu, bit) = interpolate(&mut b, &args[0], &args[1..]);
    mu.push(bit);
    let result = packed(&mut b, &mu);
    let plan = b.finish(None, result).body.compile(0, &[]).unwrap();
    let values = std::array::from_fn::<_, MESSAGE, _>(|i| E::new(i as u64 + 3, 2 * i as u64 + 1));
    let challenges = bytes()[..2 * MESSAGE]
        .iter()
        .map(|&x| E::new(x, 0))
        .chain([E::new(17, 32), E::new(37, 99)]);
    for z in challenges {
        let input: Vec<_> = std::iter::once(z)
            .chain(values)
            .flat_map(|v| [v.c0, v.c1])
            .collect();
        let Stage::Finished(done) = plan.kernel.start(&input).unwrap() else {
            panic!("interpolation needs no witness advice");
        };
        let expected: Vec<_> = rs64::weights(z)
            .into_iter()
            .chain([rs64::evaluate(&values, z)])
            .flat_map(|v| [v.c0, v.c1])
            .collect();
        assert_eq!(done.outputs, expected);
    }
}
