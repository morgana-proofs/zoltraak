//! Paired comparison of the original and shared XMSS witness layouts.
//! xmss_layout [standalone|leaf|root] [threads=10] [repeats=7] [counts=1300,1400] [fanout=2]
//! Root mode compares Original and Shared. Count is signatures per child.
//! Child proving is timed separately from the parent.
#[path = "support/xmss_fixture.rs"]
mod fixture;
#[path = "support/profile.rs"]
mod profile;
mod programs;

use lean_xmss::LeanXmssSignature;
use rcs::{
    Statement, Verifier,
    programs::{
        aggregate::{AggregateProgram, NodeProof, Segment},
        xmss_1_layer::{Claim, XmssLayout},
    },
    verifier::Header,
};
use serde_json::{Value, json};
use std::{error::Error, time::Instant};

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

fn measure(
    key: &Verifier,
    solve: impl FnOnce() -> rcs::Result<(Statement, Header, Vec<u64>)>,
    verify: impl FnOnce(&NodeProof) -> rcs::Result<()>,
) -> rcs::Result<(NodeProof, Value)> {
    let profile = profile::Profile::default();
    let guard = tracing::subscriber::set_default(profile.clone());
    let start = Instant::now();
    let (statement, header, words) = solve()?;
    let packed = Instant::now();
    let live = words.len();
    let proof = key.prove_owned(&statement, &header, words)?;
    let end = Instant::now();
    drop(guard);
    let node = NodeProof {
        statement,
        header,
        proof,
    };
    let check = Instant::now();
    verify(&node)?;
    let verify_ms = check.elapsed().as_secs_f64() * 1000.;
    let spans = profile.report();
    let phase = |name: &str| spans[name][1].as_f64().expect("missing proving span");
    let ms = |a: Instant, b: Instant| b.duration_since(a).as_secs_f64() * 1000.;
    // Header::digest encoding, excluding its fixed domain prefix and public statement.
    let header_bytes = 18 + 22 * node.header.tiles.len() + 4 * node.header.final_times.len();
    let stack = usize::from(node.header.word_bits).max(leanvm_verifier::MIN_STACKED_LOG);
    let lane = 1usize << (stack - leanvm_verifier::INITIAL_FOLDING_FACTOR);
    let stats = json!({
        "log_inv_rate": node.statement.log_inv_rate, "stack_log":stack,
        "live_words":live, "committed_words":live.max(1).next_multiple_of(lane),
        "tiles":node.header.tiles.len(), "header_bytes":header_bytes,
        "proof_bytes":node.proof.len(), "combined_bytes":node.proof.len()+header_bytes,
        "solve_pack_ms":ms(start,packed), "prove_ms":ms(packed,end), "total_ms":ms(start,end),
        "verify_ms":verify_ms, "commit_ms":phase("Tiled commitment"),
        "tiling_ms":phase("Initial tiling"), "pcs_open_ms":phase("Tiled PCS opening"),
        "keccak_prefix_ms":phase("Tiled paired Keccak rounds 11 through 1"),
    });
    Ok((node, stats))
}

fn measure_tree(
    app: &mut AggregateProgram,
    claims: &[Claim],
    sigs: &[LeanXmssSignature],
    leaf_size: usize,
    layout: XmssLayout,
) -> rcs::Result<Value> {
    app.set_leaf_layout(layout);
    let mut nodes = Vec::new();
    let mut first_leaf_ms = 0.;
    let mut all_leaves_ms = 0.;
    for (rows, signatures) in claims.chunks(leaf_size).zip(sigs.chunks(leaf_size)) {
        let segments: Vec<_> = signatures.iter().map(Segment::Singleton).collect();
        let (node, timing) = measure(
            &app.verifier,
            || {
                let prepared = app.prepare_children(rows, &segments)?;
                app.pack_prepared(rows, prepared)
            },
            |node| app.verify(rows, node).map(|_| ()),
        )?;
        if claims.len() == leaf_size {
            return Ok(timing);
        }
        if nodes.is_empty() {
            first_leaf_ms = timing["total_ms"].as_f64().unwrap();
        }
        all_leaves_ms += timing["total_ms"].as_f64().unwrap();
        nodes.push(node);
    }
    let segments: Vec<_> = nodes.iter().map(Segment::Child).collect();
    let (_, mut timing) = measure(
        &app.verifier,
        || {
            let prepared = app.prepare_children(claims, &segments)?;
            let (mut statement, header, words) = app.pack_prepared(claims, prepared)?;
            statement.log_inv_rate = 1;
            Ok((statement, header, words))
        },
        |node| app.verify(claims, node).map(|_| ()),
    )?;
    // As in aggregate_scale, use one representative leaf plus the parent.
    timing["leaf_ms"] = json!(first_leaf_ms);
    timing["sum_leaves_ms"] = json!(all_leaves_ms);
    timing["tree_work_ms"] = json!(all_leaves_ms + timing["total_ms"].as_f64().unwrap());
    timing["leaf_plus_root_ms"] = json!(first_leaf_ms + timing["total_ms"].as_f64().unwrap());
    Ok(timing)
}

fn medians(samples: &[Value]) -> Value {
    let mut result = json!({});
    for key in samples[0].as_object().unwrap().keys() {
        let mut values: Vec<_> = samples.iter().map(|s| s[key].as_f64().unwrap()).collect();
        values.sort_unstable_by(f64::total_cmp);
        result[key] = json!((values[(values.len() - 1) / 2] + values[values.len() / 2]) / 2.);
    }
    result
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut args = std::env::args().skip(1);
    let scope = args.next().unwrap_or_else(|| "standalone".into());
    let threads: usize = args.next().unwrap_or_else(|| "10".into()).parse()?;
    let repeats: usize = args.next().unwrap_or_else(|| "7".into()).parse()?;
    let counts = args.next().unwrap_or_else(|| "1300,1400".into());
    let fanout: usize = args.next().unwrap_or_else(|| "2".into()).parse()?;
    let root = scope == "root";
    if !matches!(scope.as_str(), "standalone" | "leaf" | "root")
        || threads == 0
        || repeats == 0
        || (root && fanout < 2)
        || args.next().is_some()
    {
        return Err("expected [standalone|leaf|root] [threads] [repeats] [counts] [fanout]".into());
    }
    parallel::set_num_threads(threads);
    parallel::init();
    assert_eq!(parallel::num_threads(), threads);
    let single = (scope == "standalone")
        .then(programs::xmss_single::program)
        .transpose()?;
    let mut aggregate = single
        .is_none()
        .then(programs::aggregate_dsl::program)
        .transpose()?;
    let program_id = single
        .as_ref()
        .map(|app| &app.verifier)
        .unwrap_or_else(|| &aggregate.as_ref().unwrap().verifier)
        .program_id()
        .0;
    let layouts = [
        ("original", XmssLayout::Original),
        ("shared", XmssLayout::Shared),
        ("wide", XmssLayout::Wide),
    ];
    let layouts = if root { &layouts[..2] } else { &layouts[..] };
    let mut results = Vec::new();
    for count in counts.split(',') {
        let n: usize = count.parse()?;
        if n == 0 || (root && n < 2) {
            return Err("expected positive count and at least two signatures per child".into());
        }
        let children = if root { fanout } else { 1 };
        let total = n.checked_mul(children).ok_or("batch too large")?;
        total
            .checked_mul(repeats.saturating_add(1))
            .ok_or("fixture offset overflow")?;
        let mut samples = vec![Vec::new(); layouts.len()];
        let mut runs = Vec::new();
        for run in 0..=repeats {
            let (claims, sigs): (Vec<_>, Vec<_>) =
                fixture::batch_from(run * total, total).into_iter().unzip();
            for order in 0..layouts.len() {
                let index = (run + order) % layouts.len();
                let (name, layout) = layouts[index];
                let stats = if let Some(model) = &single {
                    measure(
                        &model.verifier,
                        || model.solve_with_layout(&claims, &sigs, layout),
                        |node| {
                            assert!(
                                claims.iter().map(|c| c.words()).eq(node
                                    .statement
                                    .read_once
                                    .iter()
                                    .cloned())
                            );
                            model
                                .verifier
                                .verify(&node.statement, &node.header, &node.proof)
                        },
                    )?
                    .1
                } else {
                    measure_tree(aggregate.as_mut().unwrap(), &claims, &sigs, n, layout)?
                };
                if run > 0 {
                    samples[index].push(stats.clone());
                }
                runs.push(
                    json!({"run":run,"layout":name,"order":order,"verified":true,"metrics":stats}),
                );
            }
        }
        let mut summary = json!({});
        for (i, (name, _)) in layouts.iter().enumerate() {
            summary[*name] = medians(&samples[i]);
        }
        results.push(
            json!({"count":n,"signatures":total,"fanout":children,"medians":summary,"runs":runs}),
        );
    }
    println!(
        "{}",
        json!({"scope":scope,"threads":threads,"repeats":repeats,"warmups":1,"results":results, "program_id":program_id})
    );
    Ok(())
}
