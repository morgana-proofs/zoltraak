mod harness;
mod program;

fn main() {
    harness::run(program::program, program::dsl::program, program::dsl::definition);
}
