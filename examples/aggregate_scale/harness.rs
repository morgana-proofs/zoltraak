//! Shared driver for scripts/bench_aggregate.py.
#[allow(dead_code)]
#[path = "../support/xmss_fixture.rs"]
mod fixture;

use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature, PUB_KEY_SIZE, SIG_SIZE};
use rcs::{
    Statement,
    programs::{
        aggregate::{AggregateProgram, NodeProof, Segment},
        xmss_1_layer::Claim,
    },
    verifier::Header,
};
use std::{
    error::Error,
    fs,
    io::{Read, Seek, SeekFrom},
    path::Path,
    time::{Duration, Instant},
};

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

fn proof_id(node: &NodeProof) -> String {
    let mut hash = keccak256::Hasher::new();
    hash.update(&serde_json::to_vec(&(&node.statement, &node.header)).unwrap());
    hash.update(&node.proof);
    hash.finalize()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn save_node(dir: &Path, index: usize, node: &NodeProof) -> Result<(), Box<dyn Error>> {
    let metadata = serde_json::to_vec(&(&node.statement, &node.header))?;
    fs::write(dir.join(format!("{index}.json")), metadata)?;
    fs::write(dir.join(format!("{index}.proof")), &node.proof)?;
    Ok(())
}

fn load_node(dir: &Path, index: usize) -> Result<NodeProof, Box<dyn Error>> {
    let metadata = fs::read(dir.join(format!("{index}.json")))?;
    let (statement, header): (Statement, Header) = serde_json::from_slice(&metadata)?;
    let proof = fs::read(dir.join(format!("{index}.proof")))?;
    Ok(NodeProof {
        statement,
        header,
        proof,
    })
}

fn batch(
    records: Option<&Path>,
    offset: usize,
    count: usize,
) -> Result<(Vec<Claim>, Vec<LeanXmssSignature>), Box<dyn Error>> {
    let Some(path) = records else {
        return Ok(fixture::batch_from(offset, count).into_iter().unzip());
    };
    const RECORD: usize = PUB_KEY_SIZE + 32 + SIG_SIZE;
    let mut file = fs::File::open(path)?;
    file.seek(SeekFrom::Start(
        offset
            .checked_mul(RECORD)
            .ok_or("fixture offset overflow")?
            .try_into()?,
    ))?;
    let mut bytes = vec![0; count.checked_mul(RECORD).ok_or("fixture size overflow")?];
    file.read_exact(&mut bytes)?;
    let mut rows = Vec::with_capacity(count);
    for record in bytes.chunks_exact(RECORD) {
        let (key, rest) = record.split_at(PUB_KEY_SIZE);
        let (message, signature) = rest.split_at(32);
        let claim = Claim {
            public_key: key.try_into()?,
            message: message.try_into()?,
        };
        rows.push((claim, LeanXmssSignature::from_bytes(signature.try_into()?)));
    }
    rows.sort_by_key(|(c, _)| (LeanXmssPublicKey::from_bytes(&c.public_key), c.message));
    Ok(rows.into_iter().unzip())
}

struct Times {
    witness_ms: f64,
    pack_ms: f64,
    prove_ms: f64,
    total_ms: f64,
    words: usize,
}

fn measure_node(
    app: &AggregateProgram,
    claims: &[Claim],
    segments: &[Segment<'_>],
    log_inv_rate: u32,
) -> Result<(NodeProof, Times), Box<dyn Error>> {
    let start = Instant::now();
    let witness = app.prepare_children(claims, segments)?;
    let prepared = Instant::now();
    let (mut statement, header, words) = app.pack_prepared(claims, witness)?;
    statement.log_inv_rate = log_inv_rate;
    let packed = Instant::now();
    let word_count = words.len();
    let proof = app.verifier.prove_owned(&statement, &header, words)?;
    let end = Instant::now();
    let ms = |a: Instant, b: Instant| b.duration_since(a).as_secs_f64() * 1000.0;
    Ok((
        NodeProof {
            statement,
            header,
            proof,
        },
        Times {
            witness_ms: ms(start, prepared),
            pack_ms: ms(prepared, packed),
            prove_ms: ms(packed, end),
            total_ms: ms(start, end),
            words: word_count,
        },
    ))
}

pub fn run(build: impl FnOnce() -> rcs::Result<AggregateProgram>) -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let (required, records) = match args.as_slice() {
        [required @ .., path] if required.len() == 6 => (required, Some(Path::new(path))),
        required => (required, None),
    };
    let [mode, threads, offset, leaf_size, fanout, cache] = required else {
        return Err("expected MODE THREADS OFFSET LEAF_SIZE FANOUT CACHE [SIGNER_RECORDS]".into());
    };
    let (threads, offset, leaf_size, fanout): (usize, usize, usize, usize) = (
        threads.parse()?,
        offset.parse()?,
        leaf_size.parse()?,
        fanout.parse()?,
    );
    if threads == 0 || leaf_size < 2 || fanout < 2 {
        return Err("expected positive threads, at least two signatures and two children".into());
    }
    let count = leaf_size
        .checked_mul(fanout)
        .ok_or("fixture size overflow")?;
    offset.checked_add(count).ok_or("fixture offset overflow")?;
    let dir = Path::new(cache);
    parallel::set_num_threads(threads);
    parallel::init();
    let app = build()?;

    match mode.as_str() {
        "stage" => {
            fs::create_dir_all(dir)?;
            let mut claims = Vec::with_capacity(count);
            for i in 0..fanout {
                let (rows, signatures) = batch(records, offset + i * leaf_size, leaf_size)?;
                let proof = app.prove_direct(&rows, &signatures)?;
                app.verify(&rows, &proof).then_some(()).ok_or("aggregate proof rejected")?;
                save_node(dir, i, &proof)?;
                claims.extend(rows);
                eprintln!("offset {offset}: prepared child {}/{fanout}", i + 1);
            }
            fs::write(dir.join("claims.json"), serde_json::to_vec(&claims)?)?;
        }
        "measure" => {
            let cooldown = Duration::from_millis(
                std::env::var("RCS_BENCH_COOLDOWN_MS").map_or(Ok(0), |value| value.parse())?,
            );
            let claims: Vec<Claim> = serde_json::from_slice(&fs::read(dir.join("claims.json"))?)?;
            let children = (0..fanout)
                .map(|i| load_node(dir, i))
                .collect::<Result<Vec<_>, _>>()?;
            let (leaf_claims, signatures) = batch(records, offset, leaf_size)?;
            assert_eq!(leaf_claims, claims[..leaf_size]);
            let singletons: Vec<_> = signatures.iter().map(Segment::Singleton).collect();
            let segments: Vec<_> = children.iter().map(Segment::Child).collect();
            // Warm both complete workloads before timing either one.
            drop(measure_node(&app, &leaf_claims, &singletons, 2)?);
            drop(measure_node(&app, &claims, &segments, 1)?);

            std::thread::sleep(cooldown);
            let (leaf, lt) = measure_node(&app, &leaf_claims, &singletons, 2)?;
            app.verify(&leaf_claims, &leaf).then_some(()).ok_or("aggregate proof rejected")?;
            let leaf_id = proof_id(&leaf);
            assert_eq!(
                leaf_id,
                proof_id(&children[0]),
                "cached and fresh leaf differ"
            );

            std::thread::sleep(cooldown);
            let (root, rt) = measure_node(&app, &claims, &segments, 1)?;
            app.verify(&claims, &root).then_some(()).ok_or("aggregate proof rejected")?;
            println!(
                "{}",
                serde_json::json!({
                    "offset": offset, "threads": threads, "leaf_ms": lt.total_ms,
                    "leaf_prepare_ms": lt.witness_ms, "leaf_pack_ms": lt.pack_ms, "leaf_prove_ms": lt.prove_ms,
                    "prepare_ms": rt.witness_ms, "root_pack_ms": rt.pack_ms, "root_prove_ms": rt.prove_ms, "root_ms": rt.total_ms,
                    "leaf_words": lt.words, "root_words": rt.words, "leaf_bytes": leaf.proof.len(), "root_bytes": root.proof.len(),
                    "program_id": app.verifier.program_id().0, "leaf_log_inv_rate": leaf.statement.log_inv_rate,
                    "root_log_inv_rate": root.statement.log_inv_rate, "leaf_rows": leaf_claims.len(), "root_rows": claims.len(),
                    "leaf_id": leaf_id, "root_id": proof_id(&root),
                })
            );
        }
        _ => return Err("mode must be stage or measure".into()),
    }
    Ok(())
}
