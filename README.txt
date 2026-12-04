Tiled RCS

RCS proves executions of Boolean and native-word R1CS components with ordinary
calls, public read-once inputs, RAM, and one optional Keccak-f[1600] component.
The prover commits a single table of 64-bit words. The verifier checks the tiled
reduction and opens that table with LeanVM's mixed WHIR and ringswitch protocol.

The XMSS application uses one standalone Keccak-f component for all of its
hashes. Each valid signature makes 186 permutation calls. The component commits
the round-12 midpoint and proves the two halves together.

Build and check

  cargo check --locked --no-default-features
  RUSTFLAGS='-C target-cpu=native' cargo test --release --locked --all-features --all-targets
  cargo run --release --locked --example xmss -- --count 1 --known-answers
  cargo run --locked --no-default-features --example program_domain -- xmss

The default prover feature enables witness generation and proof construction.
A verifier-only application uses rcs::programs::xmss::verifier() to prepare
the key once, then calls verify(statement, header, proof) for each batch.
The program domain is computed during key preparation.

Benchmarks

  RUSTFLAGS='-C target-cpu=native' cargo build --release --locked --all-features --examples
  target/release/examples/xmss --backend rcs --count 8 --threads 1 --repeats 3
  target/release/examples/xmss --backend leanvm --count 8 --threads 1 --repeats 3
  target/release/examples/verify_xmss --count 8 --repeats 5
  python3 scripts/bench_xmss.py --output .local/xmss-comparison-new --counts 8 16 --threads 1 8 --fixtures 4 --repeats 3

The rcs backend runs the tiled construction. The optional leanvm-comparison
feature adds the upstream XMSS prover as a benchmark baseline. The bench
feature enables its Jemalloc allocator. The profile-verifier feature enables
phase timings. The comparison script runs matched fixtures and checks that
proof bytes agree across repetitions and thread counts within each backend.

docs/protocol.txt describes the proof and the program interfaces.
docs/xmss.txt describes signature dispatch and witness generation.
src/kernels/UPSTREAM records the kernel sources and licenses.
