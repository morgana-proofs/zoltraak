//! Export an execution verifier specialized to public inputs, as JSON on stdout.
use rcs::Verifier;
use serde::de::DeserializeOwned;
use std::{
    error::Error,
    fs::File,
    io::{self, BufReader, BufWriter, Write},
    path::Path,
};

fn read<T: DeserializeOwned>(path: &Path) -> Result<T, Box<dyn Error>> {
    Ok(serde_json::from_reader(BufReader::new(File::open(path)?))?)
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [program, statement, header] = args.as_slice() else {
        return Err("usage: extract_verifier PROGRAM.json STATEMENT.json HEADER.json".into());
    };
    let key = Verifier::new(read(Path::new(program))?)?;
    let extracted = key.extract(&read(Path::new(statement))?, &read(Path::new(header))?)?;
    let mut out = BufWriter::new(io::stdout().lock());
    serde_json::to_writer(&mut out, &extracted)?;
    out.flush()?;
    Ok(())
}
