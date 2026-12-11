//! Compile a verification key, inspect its Fiat–Shamir domain, or emit witness code.
use rcs::{
    Verifier,
    verifier::{Profile, Program},
};
use std::io::{BufWriter, Write};
mod programs;

fn compile(name: &str) -> Result<Verifier, Box<dyn std::error::Error>> {
    Ok(match name {
        "xmss" | "xmss_1_layer" => programs::xmss_single::verifier()?,
        "aggregate" => programs::aggregate_dsl::definition()?.verifier,
        path => {
            let source = rcs::Program::from_json(&std::fs::read_to_string(path)?)?;
            Verifier::new(Program::from_rcs(&source, Profile::default())?)?
        }
    })
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let arg = args.next().ok_or("expected a program name or JSON path")?;
    if arg == "--emit-rust" {
        let source = match args.next().as_deref() {
            Some("xmss_1_layer") => {
                programs::xmss_single::definition()?.signature_witness_source()?
            }
            Some("xmss_batch") => programs::xmss_single::definition()?.batch_witness_source()?,
            Some("aggregate") => {
                programs::aggregate_dsl::definition()?.recursive_witness_source()?
            }
            _ => return Err("expected xmss_1_layer, xmss_batch or aggregate".into()),
        };
        print!("{source}");
        return Ok(());
    }
    let verifier = match arg.as_str() {
        "--emit-key" => {
            let name = args
                .next()
                .ok_or("expected a program name or source JSON path")?;
            let key = compile(&name)?;
            let mut out = BufWriter::new(std::io::stdout().lock());
            serde_json::to_writer(&mut out, key.program())?;
            out.flush()?;
            return Ok(());
        }
        "--key" => {
            let path = args.next().ok_or("expected a verification key path")?;
            let program: Program = serde_json::from_slice(&std::fs::read(path)?)?;
            Verifier::new(program)?
        }
        name => compile(name)?,
    };
    println!("components {}", verifier.program().components.len());
    println!("program domain {:?}", verifier.program_id().0);
    Ok(())
}
