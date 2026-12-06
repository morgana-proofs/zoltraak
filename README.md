# Tiled RCS

RCS proves executions of Boolean and native-word R1CS components with ordinary
calls, public read-once inputs, RAM, and one optional Keccak-f[1600] component.
The prover commits a single table of 64-bit words. The verifier checks the tiled
reduction on the bits of that table and opens it with LeanVM's ringswitch and WHIR.

The XMSS application uses one standalone Keccak-f component for all of its
hashes. Each valid signature makes 186 permutation calls. The component commits
the round-12 midpoint and proves the two halves together.

## XMSS aggregation benchmark

Each leaf proves 1,400 XMSS signatures. The root aggregates 16 distinct leaf
proofs covering 22,400 signer/message pairs. Both provers used the same
signatures and 16 workers pinned to the same vCPUs on a KVM guest exposing an
Intel Core i9-13980HX. The reference was leanVM's experimental CPU prover at
commit `be190e90a279`. Times are medians of five untraced runs after warmup.

| Leaf code rate | Prover | Leaf (s) | Root (s) | Leaf + root (s) |
| :------------- | :----- | -------: | -------: | --------------: |
| 1/4            | RCS    |    0.823 |    0.639 |           1.463 |
| 1/4            | leanVM |    1.119 |    1.096 |           2.215 |
| 1/2            | RCS    |    0.681 |    0.723 |           1.403 |
| 1/2            | leanVM |    0.751 |    1.435 |           2.187 |

Both roots used code rate 1/2. The last column sums the unrounded leaf and
root medians to estimate proving latency when all 16 leaves run concurrently.
At leanVM's published leaf rate of 1/4, RCS used **34.0% less proving time**.
At the RCS production child rate of 1/2, it used **35.8% less**. The RCS run
with 1/4 children used a benchmark-specific verifier key for that rate.

At leaf rate 1/4, increasing the worker count from 8 to 16 gave a 1.18x
speedup for RCS and 1.20x for leanVM. From 4 to 16 workers the speedups
were 1.87x and 2.09x, respectively.

### Compiled witness generation

We reran the 1,400-signature leaf and the 16-child root on the same signer
records and 16 pinned workers. Each cell shows the median in milliseconds for
`master` (`fa27cf4`) → the emitted build (`8b6e52c`) over six paired runs.
Both builds used generated Rust for the XMSS signature subtree. The new build
also compiles the recursive verifier's witness kernels.

| Leaf code rate | Stage | Witness generation | Packing | Proving | Total |
| :------------- | :---- | -----------------: | ------: | ------: | ----: |
| 1/2 | XMSS leaf | 23.7 → 22.4 | 79.8 → 74.3 | 733.1 → 699.2 | 845.6 → 799.4 |
| 1/2 | Root | 120.1 → 106.1 | 33.2 → 31.6 | 713.9 → 687.7 | 867.9 → 820.2 |
| 1/4 | XMSS leaf | 24.4 → 22.9 | 80.8 → 79.0 | 837.9 → 853.8 | 940.2 → 947.6 |
| 1/4 | Root | 107.0 → 94.8 | 30.8 → 27.1 | 607.6 → 597.5 | 740.3 → 722.6 |

Root witness generation includes replaying the child verifiers and proving
the fold over their claims. It was faster with emitted code in 11 of 12 pairs.
Packing includes the Keccak round-12 midpoint. Each timed proof verified, and
both builds produced matching statement, header and proof digests for each
stage and rate. [Benchmark driver](examples/aggregate_scale.rs)

## Build and check

```sh
cargo check --locked --no-default-features
RUSTFLAGS='-C target-cpu=native' cargo test --release --locked --all-features --all-targets
cargo run --release --locked --example xmss -- --count 1 --known-answers
cargo run --locked --no-default-features --example program_domain -- xmss
```

The default `prover` feature enables witness generation and proof construction.
A verifier-only application uses `rcs::programs::xmss::verifier()` to prepare
the key once, then calls `verify(statement, header, proof)` for each batch.
The program domain is computed during key preparation.

## Benchmarks

```sh
RUSTFLAGS='-C target-cpu=native' cargo build --release --locked --all-features --examples
target/release/examples/xmss --backend rcs --count 8 --threads 1 --repeats 3
target/release/examples/xmss --backend leanvm --count 8 --threads 1 --repeats 3
target/release/examples/verify_xmss --count 8 --repeats 5
python3 scripts/bench_xmss.py --output .local/xmss-comparison-new --counts 8 16 --threads 1 8 --fixtures 4 --repeats 3
```

The `rcs` backend runs the tiled construction. The optional `leanvm-comparison`
feature adds the upstream XMSS prover as a benchmark baseline. The `bench`
feature enables its Jemalloc allocator. The `profile-verifier` feature enables
phase timings. The comparison script runs matched fixtures and checks that
proof bytes agree across repetitions and thread counts within each backend.

## Documentation

- [Protocol and program interfaces](docs/protocol.txt)
- [XMSS signature dispatch and witness generation](docs/xmss.txt)
- [Kernel sources and licenses](src/kernels/UPSTREAM)
