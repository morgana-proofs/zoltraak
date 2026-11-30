fn main() -> Result<(), Box<dyn std::error::Error>> {
    let height = std::env::args()
        .nth(1)
        .map(|s| s.parse())
        .transpose()?
        .unwrap_or(1usize);
    let leaves = (0..1usize.checked_shl(height as u32).ok_or("height")?)
        .map(|i| std::array::from_fn(|j| (i * 32 + j) as u8))
        .collect::<Vec<[u8; 32]>>();
    let (program, statement, mut execution, root) = rcs::programs::keccak_merkle::solve(&leaves);
    let verifier = rcs::Verifier::new(&program, execution.compiled().domain())?;
    let proof = rcs::prover::prove(&program, &statement, &mut execution)?;
    verifier.verify(&statement, &proof)?;
    println!(
        "Verified Keccak-256 Merkle tree with {} leaves and {} component instances.",
        leaves.len(),
        statement.counts.iter().sum::<u32>()
    );
    println!(
        "Root: {}",
        root.iter().map(|b| format!("{b:02x}")).collect::<String>()
    );
    println!("Proof: {} bytes", proof.to_bytes().len());
    Ok(())
}
