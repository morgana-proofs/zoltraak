use crate::{
    Args, ceil_log,
    measure::{self, Clock, Stages},
    word,
};
use primitives::field::F128;
use serde_json::json;

pub fn run(a: &Args) -> serde_json::Value {
    assert!(a.bits.is_power_of_two());
    let x = ceil_log(a.bits);
    let y = a.y_log.unwrap_or(ceil_log(a.count));
    let z = a.z_log.unwrap_or(ceil_log(a.components));
    assert!(y >= ceil_log(a.count) && z >= ceil_log(a.components));
    let variables = x + y + z;
    let active = a.components * a.count * a.bits;
    let extent = (((a.components - 1) << y) + a.count) << x;
    let values = (0..active)
        .map(|i| F128::new(word(2 * i as u64, a.seed), word(2 * i as u64 + 1, a.seed)))
        .collect::<Vec<_>>();
    let mut leaves = [vec![F128::ONE; extent], vec![F128::ONE; extent]];
    let mut ones = Vec::new();
    let mut end = 0;
    for c in 0..a.components {
        let start = c << (x + y);
        let len = a.count * a.bits;
        if end < start {
            ones.push(end..start);
        }
        for i in 0..len {
            leaves[0][start + i] = values[c * len + i];
            leaves[1][start + i] = values[active - 1 - c * len - i];
        }
        end = start + len;
    }
    let label = format!(
        "product-validation/{}/{}/{}/{}/{}/{}/{}",
        a.count, a.bits, a.components, y, z, a.seed, a.active_count_tree
    );
    let third = if a.active_count_tree {
        leaves[0].clone()
    } else {
        vec![F128::ONE]
    };
    let third_ones = if a.active_count_tree {
        ones.clone()
    } else {
        std::iter::once(0..1).collect()
    };
    let (proof, timings) = measure::run(
        a.repeats,
        || {
            let clock = Clock::start();
            let proof = match a.mode.as_str() {
                "rcs-product" => {
                    let mut ps = primitives::transcript::ProverState::from_label(label.as_bytes());
                    let _ = rcs::prover::validation::product_gkr(
                        variables,
                        leaves.clone(),
                        [ones.clone(), ones.clone()],
                        &mut ps,
                    );
                    ps.into_proof()
                }
                "lean-stable-product" => {
                    let mut ps =
                        stable_primitives::transcript::ProverState::from_label(label.as_bytes());
                    let values = [&leaves[0], &leaves[1], &third].map(|v| {
                        v.iter()
                            .map(|x| stable_primitives::field::F128::new(x.c0, x.c1))
                            .collect()
                    });
                    let _ = leanvm_stable_core::gkr::__prove_products(
                        variables,
                        values,
                        [ones.clone(), ones.clone(), third_ones.clone()],
                        &mut ps,
                    );
                    ps.into_proof()
                }
                "lean-experimental-product" => {
                    use leanvm_experimental_core::gkr::Leaves;
                    let data = [&leaves[0], &leaves[1], &third];
                    let known = [&ones, &ones, &third_ones];
                    let trees = std::array::from_fn(|i| {
                        let mut tree = Leaves::new(
                            data[i]
                                .iter()
                                .map(|v| primitives::field::F128::new(v.c0, v.c1))
                                .collect(),
                        );
                        tree.ones = known[i].clone();
                        tree
                    });
                    let mut ps = primitives::transcript::ProverState::from_label(label.as_bytes());
                    let _ =
                        leanvm_experimental_core::gkr::__prove_products(variables, trees, &mut ps);
                    ps.into_proof()
                }
                _ => unreachable!(),
            };
            let mut stages = Stages::new();
            stages.insert("clone_prepare_and_core", clock.elapsed());
            (proof, stages)
        },
        |proof| {
            let mut transcript = rcs::transcript::ProofTranscript::new(
                proof,
                rcs::Digest(keccak256::hash(label.as_bytes())),
                rcs::Digest([0; 32]),
                true,
            );
            let (point, claims) = if a.mode == "rcs-product" {
                let roots = [
                    transcript.next_scalar().unwrap(),
                    transcript.next_scalar().unwrap(),
                ];
                assert_eq!(roots[0], roots[1]);
                let claims =
                    rcs::verifier::product::verify_tree(&mut transcript, variables, roots).unwrap();
                (
                    claims[0].point.clone(),
                    claims.into_iter().map(|c| c.value).collect::<Vec<_>>(),
                )
            } else {
                let (_, point, values) =
                    leanvm_verifier::__verify_gkr_grand_products(variables, &mut transcript)
                        .unwrap();
                (point, values)
            };
            let point = point
                .iter()
                .map(|v| F128::new(v.c0, v.c1))
                .collect::<Vec<_>>();
            let data = [&leaves[0], &leaves[1], &third];
            for (i, claim) in claims.iter().enumerate() {
                let mut expected = F128::ONE;
                for (j, &v) in data[i].iter().enumerate() {
                    if v != F128::ONE {
                        let weight = point.iter().enumerate().fold(F128::ONE, |w, (b, &r)| {
                            w * if j >> b & 1 == 1 { r } else { F128::ONE + r }
                        });
                        expected += (v + F128::ONE) * weight;
                    }
                }
                assert_eq!(*claim, rcs::E::new(expected.c0, expected.c1));
            }
            transcript.finish().unwrap();
        },
    );
    json!({"scope":"known leaf vectors: clone + tree preparation + GKR; no fingerprinting, selection matrices, boundaries or PCS",
        "live_instances":a.count,"components":a.components,"leaves_per_instance":a.bits,"instance_log":y,"component_log":z,
        "logical_leaves_per_tree":1usize<<variables,"active_leaves_per_real_tree":active,"stored_prefix_per_real_tree":extent,
        "identity_ranges":ones,"proof_trees":if a.mode=="rcs-product" {2} else {3},
        "active_count_tree":a.active_count_tree,"third_tree_leaves":third.len(),"proof_bytes":proof.to_bytes().len(),
        "proof_hash":crate::proof_hash(&proof),"timings":timings,"verified":true})
}
