//! Compare two parents aggregating the same ordered set of 16 XMSS statements.
//! Arguments are thread count, measured repeat count and fixture offset.
#[allow(dead_code)]
#[path = "../support/xmss_fixture.rs"]
mod fixture;

use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use rcs::programs::{
    aggregate::{AggregateProgram, NodeProof, Segment},
    xmss_1_layer::Claim,
};
use rcs::verifier::View;
use serde_json::json;
use std::time::Instant;

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

fn children(
    app: &AggregateProgram,
    pairs: &[Claim],
    signatures: &[LeanXmssSignature],
) -> [Vec<NodeProof>; 2] {
    let mut cases: [Vec<NodeProof>; 2] = Default::default();
    let leaf = |rows: &[Claim], sigs: &[LeanXmssSignature]| {
        let n = app.prove_direct(rows, sigs).unwrap();
        app.verify(rows, &n).unwrap();
        n
    };
    for (rows, sigs) in pairs.chunks_exact(8).zip(signatures.chunks_exact(8)) {
        cases[0].push(leaf(rows, sigs));
        let a = leaf(&rows[..4], &sigs[..4]);
        let b = leaf(&rows[4..], &sigs[4..]);
        let n = app
            .prove(rows, &[Segment::Child(&a), Segment::Child(&b)])
            .unwrap();
        app.verify(rows, &n).unwrap();
        cases[1].push(n);
    }
    cases
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub fn run(
    reference: impl FnOnce() -> rcs::Result<AggregateProgram>,
    dsl: impl FnOnce() -> rcs::Result<AggregateProgram>,
    definition: impl FnOnce() -> rcs::Result<AggregateProgram>,
) {
    if std::env::args().nth(1).as_deref() == Some("--emit-rust") {
        print!("{}", definition().unwrap().recursive_witness_source().unwrap());
        return;
    }
    let mut args = std::env::args()
        .skip(1)
        .map(|s| s.parse::<usize>().unwrap());
    let threads = args.next().unwrap_or(1);
    let repeats = args.next().unwrap_or(3);
    let offset = args.next().unwrap_or(16);
    assert!(threads > 0 && repeats > 0 && args.next().is_none());
    parallel::set_num_threads(threads);
    let mut batch = fixture::batch_from(offset, 16);
    batch.sort_by_key(|(c, _)| (LeanXmssPublicKey::from_bytes(&c.public_key), c.message));
    let (pairs, signatures): (Vec<_>, Vec<_>) = batch.into_iter().unzip();
    let apps = [
        ("reference", reference().unwrap()),
        ("dsl", dsl().unwrap()),
    ];
    for (name, app) in &apps {
        let p = app.verifier.program();
        println!(
            "{}",
            json!({"event":"program","backend":name,"id":hex(&app.verifier.program_id().0),
            "components":p.components.len(),"tuple_words":p.tuple_words,"tensor_entries":p.tensor.len()})
        );
    }
    let cases = apps
        .each_ref()
        .map(|(_, app)| children(app, &pairs, &signatures));
    // Warm both implementations. Alternate their measured order at each depth.
    for sample in 0..=repeats {
        for shape in 0..2 {
            for position in 0..2 {
                let index = (position + sample + shape) % 2;
                let (name, app) = &apps[index];
                let kids = &cases[index][shape];
                let start = Instant::now();
                let prep = app
                    .prepare_children(
                        &pairs,
                        &[Segment::Child(&kids[0]), Segment::Child(&kids[1])],
                    )
                    .unwrap();
                let expected = prep.output.clone();
                let packed_at = Instant::now();
                let (statement, header, words) = app.pack_prepared(&pairs, prep).unwrap();
                let nwords = words.len();
                let proof_at = Instant::now();
                let proof = app
                    .verifier
                    .prove_owned(&statement, &header, words)
                    .unwrap();
                let end = Instant::now();
                let node = NodeProof {
                    statement,
                    header,
                    proof,
                };
                assert_eq!(app.verify(&pairs, &node).unwrap(), expected);
                let verify_ms = end.elapsed().as_secs_f64() * 1e3;
                let ms = |from: Instant, to: Instant| (to - from).as_secs_f64() * 1e3;
                let case = ["direct", "recursive"][shape];
                if sample == 0 {
                    let mut by_component = vec![0usize; node.statement.counts.len()];
                    for tile in &node.header.tiles {
                        let bits = tile.local.free_bits + tile.instance_bits
                            - 6 * u8::from(tile.view == View::Bit);
                        by_component[tile.component as usize] += 1usize << bits;
                    }
                    assert_eq!(by_component.iter().sum::<usize>(), nwords);
                    let proof = &node.proof;
                    let mut id = keccak256::Hasher::new();
                    id.update(&serde_json::to_vec(&(&node.statement, &node.header)).unwrap());
                    id.update(proof);
                    println!(
                        "{}",
                        json!({"event":"layout","backend":name,"shape":case,"threads":threads,
                        "offset":offset,"words":nwords,"stack_log":node.header.word_bits,"tiles":node.header.tiles.len(),
                        "proof_bytes":proof.len(),"proof_id":hex(&id.finalize()),
                        "visits":node.statement.counts,"component_words":by_component})
                    );
                } else {
                    println!(
                        "{}",
                        json!({"event":"sample","sample":sample,"backend":name,"shape":case,
                        "threads":threads,"offset":offset,"prepare_ms":ms(start,packed_at),"pack_ms":ms(packed_at,proof_at),
                        "prove_ms":ms(proof_at,end),"total_ms":ms(start,end),"verify_ms":verify_ms})
                    );
                }
            }
        }
    }
}
