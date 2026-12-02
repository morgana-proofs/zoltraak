Pinned Flock prover source: d5050a6baaccec3270c0609dd74c9f8d75dd5f24.
Restored Keccak sources from the parent of removal commit 0f0d632.
MIT OR Apache-2.0; upstream license texts included.

Local adaptations: current union/PCS API for the triple encoder, BatchMajor
transport, an in-place eight-permutation witness driver with zero inactive rows,
and private geometry metadata. The actual constraints are checked by the restored
KeccakLincheckCircuit; no public fake matrix-checking API is exposed.
