//! Single-process comparisons with an explicit thread count. Results are JSON on stdout.

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

mod lean_keccak;
mod measure;
mod product;
mod profile;
mod rcs_case;

use serde_json::json;

#[derive(Clone)]
pub struct Args {
    pub mode: String,
    pub count: usize,
    pub bits: usize,
    pub components: usize,
    pub united: bool,
    pub repeats: usize,
    pub y_log: Option<usize>,
    pub z_log: Option<usize>,
    pub depth: usize,
    pub seed: u64,
    pub active_count_tree: bool,
    pub threads: usize,
    pub trace: bool,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut arguments = std::env::args().skip(1);
    let mut a = Args {
        mode: arguments.next().ok_or("expected a mode")?,
        count: 16,
        bits: 1024,
        components: 3,
        united: false,
        repeats: 5,
        y_log: None,
        z_log: None,
        depth: 24,
        seed: 7,
        active_count_tree: false,
        threads: 1,
        trace: false,
    };
    while let Some(key) = arguments.next() {
        match key.as_str() {
            "--united" => a.united = true,
            "--active-count-tree" => a.active_count_tree = true,
            "--trace" => a.trace = true,
            _ => {
                let value = arguments.next().ok_or("missing option value")?;
                match key.as_str() {
                    "--count" => a.count = value.parse()?,
                    "--bits" => a.bits = value.parse()?,
                    "--components" => a.components = value.parse()?,
                    "--repeats" => a.repeats = value.parse()?,
                    "--y-log" => a.y_log = Some(value.parse()?),
                    "--z-log" => a.z_log = Some(value.parse()?),
                    "--depth" => a.depth = value.parse()?,
                    "--seed" => a.seed = value.parse()?,
                    "--threads" => a.threads = value.parse()?,
                    _ => return Err(format!("unknown option {key}").into()),
                }
            }
        }
    }
    assert!(a.count > 0 && a.components > 0 && a.repeats > 0 && a.threads > 0);
    let stable = a.mode.starts_with("lean-stable");
    if stable {
        stable_parallel::set_num_threads(a.threads);
        stable_parallel::init();
        assert_eq!(stable_parallel::num_threads(), a.threads);
    } else {
        parallel::set_num_threads(a.threads);
        parallel::init();
        assert_eq!(parallel::num_threads(), a.threads);
    }
    let profile = profile::Profile::default();
    let _guard = a
        .trace
        .then(|| tracing::subscriber::set_default(profile.clone()));
    let result = match a.mode.as_str() {
        "padding" | "rcs-keccak" => rcs_case::run(&a),
        "lean-stable-keccak" => lean_keccak::stable(&a),
        "lean-experimental-keccak" => lean_keccak::experimental(&a),
        "rcs-product" | "lean-stable-product" | "lean-experimental-product" => product::run(&a),
        _ => return Err("unknown mode".into()),
    };
    let envelope = json!({"schema":3,"protocol_version":if a.mode.starts_with("lean-") {1} else {rcs::PROTOCOL_VERSION},"threads":a.threads,"mode":a.mode,"seed":a.seed,"repeats":a.repeats,
        "architecture":std::env::consts::ARCH,"native_build":cfg!(target_feature="avx2"),
        "pclmul":cfg!(target_feature="pclmulqdq"),"vpclmul":cfg!(target_feature="vpclmulqdq"),
        "gfni":cfg!(target_feature="gfni"),"result":result,"trace":a.trace.then(|| profile.report())});
    println!("{}", serde_json::to_string(&envelope)?);
    Ok(())
}

pub fn ceil_log(n: usize) -> usize {
    if n <= 1 {
        0
    } else {
        (n - 1).ilog2() as usize + 1
    }
}
pub fn word(mut index: u64, seed: u64) -> u64 {
    index = index.wrapping_add(seed).wrapping_add(0x9e3779b97f4a7c15);
    index = (index ^ (index >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    index = (index ^ (index >> 27)).wrapping_mul(0x94d049bb133111eb);
    index ^ (index >> 31)
}
pub fn inputs(a: &Args) -> Vec<[u64; 25]> {
    (0..a.count)
        .map(|i| std::array::from_fn(|j| word((25 * i + j) as u64, a.seed)))
        .collect()
}
pub fn outputs(inputs: &[[u64; 25]]) -> Vec<[u64; 25]> {
    inputs
        .iter()
        .map(|s| {
            let mut s = *s;
            keccak256::keccak_f(&mut s);
            s
        })
        .collect()
}
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
pub fn proof_hash(proof: &rcs::Proof) -> String {
    hex(&keccak256::hash(&proof.to_bytes()))
}
pub fn data_hash(inputs: &[[u64; 25]]) -> String {
    let bytes = inputs
        .iter()
        .flatten()
        .flat_map(|w| w.to_le_bytes())
        .collect::<Vec<_>>();
    hex(&keccak256::hash(&bytes))
}
