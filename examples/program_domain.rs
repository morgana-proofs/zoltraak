//! Inspect a prepared program and print its Fiat-Shamir domain.
use rcs::{
    Verifier,
    programs::xmss,
    verifier::{Profile, Program},
};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let arg = std::env::args()
        .nth(1)
        .ok_or("expected xmss or an RCS program JSON path")?;
    let verifier = if arg == "xmss" {
        xmss::verifier()?
    } else {
        let program = rcs::Program::from_json(&std::fs::read_to_string(arg)?)?;
        Verifier::new(Program::from_rcs(&program, Profile::default())?)?
    };
    println!("components {}", verifier.program().components.len());
    println!("program domain {:?}", verifier.program_id().0);
    Ok(())
}
