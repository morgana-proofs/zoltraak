use std::{
    env,
    ffi::OsString,
    fs::{self, File},
    io,
    path::{Path, PathBuf},
    process::{self, Command},
    time::{SystemTime, UNIX_EPOCH},
};

const WITNESS_MANIFEST: &str = r#"[package]
name = "zoltraak-witness"
version = "0.1.0"
edition = "2024"
publish = false
license = "MIT OR Apache-2.0"

[features]
fast-field = ["zoltraak-witness-runtime/fast-field"]

[dependencies]
zoltraak-witness-runtime = { path = "../../witness-runtime", features = ["field", "keccak"] }
"#;

const WITNESS_LIB: &str = r#"//! Generated witness kernels. Regenerate with cargo xtask codegen.

pub use zoltraak_witness_runtime::{E, K, NativeError, NativeHost};

#[rustfmt::skip]
pub mod xmss_1_layer;
#[rustfmt::skip]
pub mod xmss_batch;

#[cfg(feature = "fast-field")]
#[rustfmt::skip]
pub mod recursive;

#[cfg(feature = "fast-field")]
#[rustfmt::skip]
pub mod recursive_rs64;
"#;

const MODULES: [(&str, &str); 4] = [
    ("xmss_1_layer", "xmss_1_layer.rs"),
    ("xmss_batch", "xmss_batch.rs"),
    ("aggregate", "recursive.rs"),
    ("aggregate_rs64", "recursive_rs64.rs"),
];

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args_os().skip(1);
    match args.next().as_deref().and_then(|cmd| cmd.to_str()) {
        Some("codegen") => codegen(args.collect()),
        Some("--help" | "-h") => {
            println!("Usage: cargo xtask codegen [CARGO_OPTIONS]");
            Ok(())
        }
        _ => Err("usage: cargo xtask codegen [CARGO_OPTIONS]".into()),
    }
}

fn codegen(cargo_args: Vec<OsString>) -> Result<(), Box<dyn std::error::Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let local = root.join(".local");
    fs::create_dir_all(&local)?;
    let lock = File::options()
        .write(true)
        .create(true)
        .truncate(false)
        .open(local.join("witness-codegen.lock"))?;
    lock.lock()?;

    let destination = local.join("witness");
    let source = destination.join("src");
    let manifest = destination.join("Cargo.toml");
    fs::create_dir_all(&source)?;

    let nonce = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let directory = local.join(format!("witness-codegen-{}-{nonce}", process::id()));
    fs::create_dir(&directory)?;
    let staging = Staging(directory);
    fs::write(staging.0.join("Cargo.toml"), WITNESS_MANIFEST)?;
    fs::write(staging.0.join("lib.rs"), WITNESS_LIB)?;

    // Cargo resolves the witness dev dependency before building the example.
    // On first use, the no-prover codegen example can link an empty library.
    if !manifest.exists() {
        fs::write(source.join("lib.rs"), "")?;
        fs::copy(staging.0.join("Cargo.toml"), &manifest)?;
    }

    let cargo = env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    for (program, module) in MODULES {
        let status = Command::new(&cargo)
            .current_dir(root)
            .args(["run", "--quiet", "--locked", "--no-default-features"])
            .args(&cargo_args)
            .args(["--example", "program_domain", "--", "--emit-rust", program])
            .stdout(File::create(staging.0.join(module))?)
            .status()?;
        if !status.success() {
            return Err(format!("witness codegen for {program} failed ({status})").into());
        }
    }

    install(&staging.0.join("Cargo.toml"), &manifest)?;
    for (_, module) in MODULES {
        install(&staging.0.join(module), &source.join(module))?;
    }
    install(&staging.0.join("lib.rs"), &source.join("lib.rs"))?;
    println!("Generated witness crate in .local/witness");
    Ok(())
}

fn install(from: &Path, to: &Path) -> io::Result<()> {
    let generated = fs::read(from)?;
    match fs::read(to) {
        Ok(current) if current == generated => return Ok(()),
        Ok(_) => {}
        Err(err) if err.kind() == io::ErrorKind::NotFound => {}
        Err(err) => return Err(err),
    }
    // Cargo must see a newer source after it has compiled the bootstrap crate.
    File::options()
        .write(true)
        .open(from)?
        .set_modified(SystemTime::now())?;
    fs::rename(from, to)
}

struct Staging(PathBuf);

impl Drop for Staging {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
