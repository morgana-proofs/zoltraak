mod harness;
#[allow(dead_code)]
mod program;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    harness::run(program::program)
}
