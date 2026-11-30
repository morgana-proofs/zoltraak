//! Offline generation of a program's optional content-derived domain separator.

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let argument = std::env::args()
        .nth(1)
        .ok_or("expected xmss or a program JSON path")?;
    let program = if argument == "xmss" {
        rcs::programs::xmss::program()
    } else {
        rcs::Program::from_json(&std::fs::read_to_string(argument)?)?
    };
    let domain = program.digest()?;
    println!("rcs::Digest({:?})", domain.0);
    Ok(())
}
