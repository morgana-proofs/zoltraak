mod harness;
mod program;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    harness::run(program::program, program::verifier, &program::COMPONENT_NAMES)
}
