//! Print a prepared program's Fiat-Shamir domain, or emit its compiled witness.
use rcs::{
    Verifier,
    programs::{aggregate::AggregateProgram, xmss_1_layer, xmss_legacy},
    verifier::{Profile, Program},
};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let arg = args.next().ok_or("expected a program name or JSON path")?;
    if arg == "--emit-rust" {
        let source = match args.next().as_deref() {
            Some("xmss_1_layer") => xmss_1_layer::XmssProgram::new()?.signature_witness_source()?,
            Some("xmss_batch") => xmss_1_layer::XmssProgram::new()?.batch_witness_source()?,
            Some("xmss_legacy") => {
                xmss_legacy::dsl::XmssProgram::new()?.signature_witness_source()?
            }
            Some("aggregate") => AggregateProgram::new_dsl()?.recursive_witness_source()?,
            _ => return Err("expected xmss_1_layer, xmss_batch, xmss_legacy or aggregate".into()),
        };
        print!("{source}");
        return Ok(());
    }
    let verifier = match arg.as_str() {
        "xmss" | "xmss_1_layer" => xmss_1_layer::verifier()?,
        "xmss_legacy" => xmss_legacy::verifier()?,
        path => {
            let program = rcs::Program::from_json(&std::fs::read_to_string(path)?)?;
            Verifier::new(Program::from_rcs(&program, Profile::default())?)?
        }
    };
    println!("components {}", verifier.program().components.len());
    println!("program domain {:?}", verifier.program_id().0);
    Ok(())
}
