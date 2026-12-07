mod harness;
mod program;

fn main() {
    harness::run(program::definition, program::program, &program::COMPONENT_NAMES);
}
