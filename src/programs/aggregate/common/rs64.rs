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

#[cfg(all(test, feature = "prover"))]
#[test]
fn interpolation_rejects_a_consistent_claim_for_the_wrong_message() {
    use super::{fields, wires};
    use crate::{
        description::{FieldAffine, Relation},
        dsl::Stage,
        verifier::rs64,
    };

    // The only inputs are z, the message and the claimed evaluation.
    // No transcript, call ports or receiving gate can reject the forgery.
    let words = 2 * (MESSAGE + 2);
    let mut b = Builder::new(words, 0);
    let args = fields(&wires(0, words));
    let (_, claim) = interpolate(&mut b, &args[0], &args[1..=MESSAGE]);
    b.zero(claim.add(&args[MESSAGE + 1]));
    let plan = b.finish(None, vec![]).body.compile(0, &[]).unwrap();
    assert!(plan.component.left.is_empty() && plan.component.right.is_empty());
    let Relation::FieldR1cs { rows } = &plan.component.relation else {
        panic!("expected field constraints");
    };
    let z = E::new(17, 32); // Outside both domains, so every message weight is nonzero.
    let witness = |message: [E; MESSAGE]| {
        let value = rs64::evaluate(&message, z);
        let input: Vec<_> = std::iter::once(z)
            .chain(message)
            .chain([value])
            .flat_map(|v| [v.c0, v.c1])
            .collect();
        let Stage::Finished(done) = plan.kernel.start(&input).unwrap() else {
            panic!("interpolation needs no witness advice");
        };
        let [(_, frame)] = done.frames;
        assert!(frame.starts_with(&input));
        (frame, value)
    };
    let violations = |frame: &[u64]| {
        let eval = |form: &FieldAffine| {
            let [lo, hi] = form.constant;
            form.terms.iter().fold(E::new(lo, hi), |acc, &(i, [a, b])| {
                acc + E::new(frame[i as usize], 0) * E::new(a, b)
            })
        };
        rows.iter()
            .filter_map(|[a, b, c]| {
                let residual = eval(a) * eval(b) + eval(c);
                if residual == crate::transcript::ZERO {
                    return None;
                }
                assert!(
                    !a.terms.is_empty() && !b.terms.is_empty(),
                    "linear constraint failed"
                );
                Some(residual)
            })
            .collect::<Vec<_>>()
    };

    let message = std::array::from_fn(|i| E::new(i as u64 + 3, 2 * i as u64 + 1));
    let (honest, expected) = witness(message);
    assert!(violations(&honest).is_empty());
    for i in 0..MESSAGE {
        // Regenerate all products and the claim together. Restore only the
        // original input, leaving every downstream equality satisfied.
        let mut altered = message;
        altered[i] += ONE;
        let (mut forged, value) = witness(altered);
        assert_ne!(value, expected);
        assert!(violations(&forged).is_empty());
        let limb = 2 + 2 * i;
        forged[limb] = honest[limb];
        assert_eq!(violations(&forged), [expected + value], "message index {i}");
    }
}
