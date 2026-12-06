//! Shared driver for scripts/bench_aggregate.py.
#[allow(dead_code)]
#[path = "support/xmss_fixture.rs"]
mod fixture;

use rcs::{
    Proof, Statement,
    programs::{
        aggregate::{AggregateProgram, NodeProof, Segment},
        xmss::Claim,
    },
    verifier::Header,
};
use std::{error::Error, fs, path::Path, time::Instant};

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

fn proof_id(node: &NodeProof) -> String {
    let mut hash = keccak256::Hasher::new();
    hash.update(&serde_json::to_vec(&(&node.statement, &node.header)).unwrap());
    hash.update(&node.proof.to_bytes());
    hash.finalize().iter().map(|byte| format!("{byte:02x}")).collect()
}

fn save_node(dir: &Path, index: usize, node: &NodeProof) -> Result<(), Box<dyn Error>> {
    let metadata = serde_json::to_vec(&(&node.statement, &node.header))?;
    fs::write(dir.join(format!("{index}.json")), metadata)?;
    fs::write(dir.join(format!("{index}.proof")), node.proof.to_bytes())?;
    Ok(())
}

fn load_node(dir: &Path, index: usize) -> Result<NodeProof, Box<dyn Error>> {
    let metadata = fs::read(dir.join(format!("{index}.json")))?;
    let (statement, header): (Statement, Header) = serde_json::from_slice(&metadata)?;
    let bytes = fs::read(dir.join(format!("{index}.proof")))?;
    let proof = Proof::from_bytes(&bytes).ok_or("invalid cached child proof")?;
    Ok(NodeProof { statement, header, proof })
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [mode, threads, offset, leaf_size, fanout, cache] = args.as_slice() else {
        return Err("expected MODE THREADS OFFSET LEAF_SIZE FANOUT CACHE".into());
    };
    let (threads, offset, leaf_size, fanout): (usize, usize, usize, usize) =
        (threads.parse()?, offset.parse()?, leaf_size.parse()?, fanout.parse()?);
    if threads == 0 || leaf_size < 2 || fanout < 2 {
        return Err("expected positive threads, at least two signatures and two children".into());
    }
    let count = leaf_size.checked_mul(fanout).ok_or("fixture size overflow")?;
    offset.checked_add(count).ok_or("fixture offset overflow")?;
    let dir = Path::new(cache);
    parallel::set_num_threads(threads);
    parallel::init();
    let app = AggregateProgram::new_dsl()?;

    match mode.as_str() {
        "stage" => {
            fs::create_dir_all(dir)?;
            let mut claims = Vec::with_capacity(count);
            for i in 0..fanout {
                let (rows, signatures): (Vec<_>, Vec<_>) =
                    fixture::batch_from(offset + i * leaf_size, leaf_size).into_iter().unzip();
                let proof = app.prove_direct(&rows, &signatures)?;
                app.verify(&rows, &proof)?;
                save_node(dir, i, &proof)?;
                claims.extend(rows);
                eprintln!("offset {offset}: prepared child {}/{fanout}", i + 1);
            }
            fs::write(dir.join("claims.json"), serde_json::to_vec(&claims)?)?;
        }
        "measure" => {
            let (warmup, warmup_signatures): (Vec<_>, Vec<_>) =
                fixture::batch_from(1, 3).into_iter().unzip();
            app.prove_direct(&warmup, &warmup_signatures)?;
            let claims: Vec<Claim> = serde_json::from_slice(&fs::read(dir.join("claims.json"))?)?;
            let children = (0..fanout)
                .map(|i| load_node(dir, i))
                .collect::<Result<Vec<_>, _>>()?;
            let (leaf_claims, signatures): (Vec<_>, Vec<_>) =
                fixture::batch_from(offset, leaf_size).into_iter().unzip();
            assert_eq!(leaf_claims, claims[..leaf_size]);

            let start = Instant::now();
            let leaf = app.prove_direct(&leaf_claims, &signatures)?;
            let leaf_ms = start.elapsed().as_secs_f64() * 1000.;
            app.verify(&leaf_claims, &leaf)?;
            let leaf_id = proof_id(&leaf);
            assert_eq!(leaf_id, proof_id(&children[0]), "cached and fresh leaf differ");

            let segments: Vec<_> = children.iter().map(Segment::Child).collect();
            let start = Instant::now();
            let prepared = app.prepare_children(&claims, &segments)?;
            let prepare_ms = start.elapsed().as_secs_f64() * 1000.;
            let (statement, header, words) = app.pack_prepared(&claims, prepared)?;
            let proof = app.verifier.prove_owned(&statement, &header, words)?;
            let root_ms = start.elapsed().as_secs_f64() * 1000.;
            let root = NodeProof { statement, header, proof };
            app.verify(&claims, &root)?;
            println!("{}", serde_json::json!({
                "offset": offset, "threads": threads, "leaf_ms": leaf_ms,
                "prepare_ms": prepare_ms, "root_ms": root_ms,
                "leaf_id": leaf_id, "root_id": proof_id(&root),
            }));
        }
        _ => return Err("mode must be stage or measure".into()),
    }
    Ok(())
}
