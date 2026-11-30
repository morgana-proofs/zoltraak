RCS

Recursive constraint systems over Boolean circuits, with one packed witness
commitment. Components use affine A*B+C layers, ordinary calls, RAM and public
read-once inputs. Proof verification is a sequence of oracle reductions ending
in one WHIR opening. The current description and proof protocol is version 10.

The prover uses native 16-instance packs for generic components and the donor's
512-instance kernels for exact 24-round Keccak components. Component and layer
provers can be overridden without adding Send bounds to their owning objects.

Build and check

  RUSTFLAGS='-C target-cpu=native' cargo test --release --locked --all-features --all-targets
  cargo check --locked --no-default-features
  cargo run --release --locked --example keccak_merkle -- 2

Rust 1.98.1 is selected by rust-toolchain.toml. LeanVM dependencies are pinned to
https://github.com/morgana-proofs/leanVM at revision
43728bca6cfc589cff7c400f05775891d84f6ad0. A local LeanVM checkout is unnecessary.
Copied kernels and their licenses are recorded in src/kernels/UPSTREAM.

Features

  prover              Default: witness storage and the generic prover.
  bench               XMSS examples use the donor Jemalloc allocator.
  leanvm-comparison   Adds the matching LeanVM XMSS benchmark backend.
  profile-verifier    Enables verifier tracing spans.

Without default features, the program description, compiler and verifier remain
available. Program domains are generated offline and supplied to fixed verifier
and prover configurations; verification does not serialize or hash the program.

Examples and benchmarks

  keccak_merkle   End-to-end Keccak-256 Merkle tree proof.
  xmss            Full private-signature XMSS batch proof and timings.
  verify_xmss     Repeated verification and phase attribution.
  program_domain  Offline domain generation for XMSS or a program JSON file.

  RUSTFLAGS='-C target-cpu=native' cargo build --release --locked --all-features --example xmss
  target/release/examples/xmss --count 16 --threads 8 --repeats 3
  target/release/examples/xmss --backend leanvm --count 16 --threads 8 --repeats 3
  python3 scripts/bench_xmss.py --output .local/xmss-comparison --counts 16 32 64 --threads 1 8 --fixtures 30 --repeats 3

The comparison script runs matched fixtures sequentially in balanced, shuffled
pairs. It verifies warmups, checks timed proof bytes and cross-thread hashes,
and records raw samples and source/binary metadata. Times use Instant, with
tracing and CPU affinity disabled by default.

Documentation

  docs/protocol.txt                Description format, reductions and kernels.
  docs/xmss.txt                    XMSS components, witness flow and API.
  docs/xmss-comparison-final.txt    Final comparison with LeanVM.

Correctness tests cover generic Boolean maps, partial packs and blocks, padding,
custom provers, tampered transcripts and witnesses, call/RAM/read-once semantics,
Merkle proofs and the upstream XMSS verification-vector corpus.
