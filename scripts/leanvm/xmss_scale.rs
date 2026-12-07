//! Built as a leanvm-bench example at each stock revision by bench_aggregate.py.
use aggregation::{AggregateClaims, AggregateProof, OutputClaims, aggregate, signers_cache};
use experimental_dispatch::ExperimentalProver;
use isa::Prover;
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature, PUB_KEY_SIZE, SIG_SIZE};
use std::{
    env,
    error::Error,
    fs,
    io::{BufWriter, Write},
    path::Path,
    time::Instant,
};

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

type Signer = (LeanXmssPublicKey, [u8; 32], LeanXmssSignature);

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [mode, threads, offset, leaf, fanout, cache, records] = args.as_slice() else {
        return Err("expected MODE THREADS OFFSET LEAF FANOUT CACHE RECORDS".into());
    };
    let (threads, offset, leaf, fanout): (usize, usize, usize, usize) = (
        threads.parse()?,
        offset.parse()?,
        leaf.parse()?,
        fanout.parse()?,
    );
    ExperimentalProver::set_num_threads(threads);
    ExperimentalProver::init();
    let dir = Path::new(cache);
    let count = leaf.checked_mul(fanout).ok_or("signer count overflow")?;
    if mode == "export" {
        let raw = signers_cache::get_signers::<ExperimentalProver>(
            offset.checked_add(count).ok_or("signer offset overflow")?,
        );
        let mut out = BufWriter::new(fs::File::create(records)?);
        for (pk, message, sig) in raw {
            out.write_all(&pk.to_bytes())?;
            out.write_all(&message)?;
            out.write_all(&sig.to_bytes())?;
        }
        out.flush()?;
        return Ok(());
    }
    let bytes = fs::read(records)?;
    const RECORD: usize = PUB_KEY_SIZE + 32 + SIG_SIZE;
    let records = bytes
        .as_chunks::<RECORD>()
        .0
        .get(offset..offset.checked_add(count).ok_or("signer offset overflow")?)
        .ok_or("short signer file")?;
    let raw: Vec<Signer> = records
        .iter()
        .map(|r| {
            let (pk, rest) = r.split_first_chunk().unwrap();
            let (msg, sig) = rest.split_first_chunk().unwrap();
            (
                LeanXmssPublicKey::from_bytes(pk),
                *msg,
                LeanXmssSignature::from_bytes(sig.try_into().unwrap()),
            )
        })
        .collect();
    let expected = |rows: &[Signer]| {
        let mut pairs: Vec<_> = rows.iter().map(|(pk, m, _)| (*pk, *m)).collect();
        pairs.sort_unstable();
        assert!(pairs.windows(2).all(|p| p[0] < p[1]));
        AggregateClaims {
            lean_xmss: pairs,
            ..Default::default()
        }
    };
    aggregation::unified_guest();
    let prove_leaf = |rows: &[Signer]| {
        aggregate::<ExperimentalProver>(&[], rows.to_vec(), vec![], None, OutputClaims::All, 2)
    };
    if mode == "stage" {
        fs::create_dir_all(dir)?;
        for (i, rows) in raw.chunks_exact(leaf).enumerate() {
            let (claims, proof, _) = prove_leaf(rows)?;
            assert_eq!(claims, expected(rows));
            assert!(proof.verify(&claims));
            fs::write(dir.join(format!("{i}.proof")), proof.to_bytes())?;
        }
        return Ok(());
    }
    if mode != "measure" {
        return Err("unknown mode".into());
    }
    let mut children = Vec::with_capacity(fanout);
    for (i, rows) in raw.chunks_exact(leaf).enumerate() {
        let proof = AggregateProof::from_bytes(&fs::read(dir.join(format!("{i}.proof")))?)
            .ok_or("invalid cached proof")?;
        children.push((expected(rows), proof));
    }
    let root_claims = expected(&raw);
    let prove_root =
        || aggregate::<ExperimentalProver>(&children, vec![], vec![], None, OutputClaims::All, 1);
    drop(prove_leaf(&raw[..leaf])?);
    drop(prove_root()?);
    let start = Instant::now();
    let (lc, lp, ls) = prove_leaf(&raw[..leaf])?;
    let leaf_ms = start.elapsed().as_secs_f64() * 1000.;
    assert_eq!(lc, children[0].0);
    assert!(lp.verify(&lc));
    assert_eq!(lp.to_bytes(), children[0].1.to_bytes());
    let start = Instant::now();
    let (rc, rp, rs) = prove_root()?;
    let root_ms = start.elapsed().as_secs_f64() * 1000.;
    assert_eq!(rc, root_claims);
    assert!(rp.verify(&rc));
    println!(
        "{{\"leaf_ms\":{leaf_ms},\"root_ms\":{root_ms},\"leaf_words\":{},\"root_words\":{},\"leaf_rows\":{leaf},\"root_rows\":{count},\"leaf_bytes\":{},\"root_bytes\":{},\"leaf_cycles\":{},\"root_cycles\":{},\"protocol_version\":{},\"threads\":{threads},\"leaf_log_inv_rate\":2,\"root_log_inv_rate\":1}}",
        ls.total_committed,
        rs.total_committed,
        lp.to_bytes().len(),
        rp.to_bytes().len(),
        ls.cycles,
        rs.cycles,
        aggregation::PROTOCOL_VERSION
    );
    Ok(())
}
