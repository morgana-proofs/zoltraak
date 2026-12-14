mod harness;
mod program;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [flag, tail @ ..] if flag == "--rs64" => harness::run(program::program_rs64, tail),
        args => harness::run(program::program, args),
    }
}
