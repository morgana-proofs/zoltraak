# Tiled RCS

RCS proves executions of Boolean and native-word R1CS components with ordinary
calls, public read-once inputs, RAM, and one optional Keccak-f[1600] component.
The prover commits a single table of 64-bit words. The verifier checks the tiled
reduction on the bits of that table and opens it with LeanVM's ringswitch and WHIR.

The current XMSS program, `xmss_1_layer`, verifies a 1,556-byte signature
with one height-32 authentication path. It makes 100 Keccak-f calls per
signature. Compiled Rust witness kernels drive the batch and the signature
checks. All hashes use the native permutation and its round-12 midpoint.
The previous two-layer signature format is available as `xmss_legacy`.
Rebuild cached proofs when switching to the new WHIR proof encoding.

## Single-layer XMSS aggregation benchmark

The benchmark uses 1,300 signatures per leaf and 16 distinct children per
root, covering 20,800 signer/message pairs. It uses the same signer records
for RCS, stock leanVM at the website revision, and stock leanVM at the fork's
upstream base. Leaves use code rate 1/4 and roots use 1/2. The reported
latency adds one leaf median and one root median.

Five warmed measurements ran sequentially on the same 16 pinned vCPUs
(0–15) of a KVM guest exposing an Intel Core i9-13980HX. Each timed leaf
and root verified against its full set of signer/message pairs.

| Prover | Leaf (s) | Root (s) | One leaf + root (s) | Leaf proof (bytes) | Root proof (bytes) |
| :----- | -------: | -------: | ------------------: | -----------------: | -----------------: |
| RCS, compiled DSL | 0.485 | 0.710 | **1.195** | 218,401 | 271,937 |
| leanVM website, `2af6d8f49` | 0.644 | 1.102 | 1.746 | 210,164 | 286,136 |
| leanVM upstream, `5e77be1c` | 0.672 | 1.148 | 1.821 | 209,272 | 285,024 |

RCS proof sizes count the execution proof stream. Its header and deferred
claims travel separately. LeanVM sizes use its serialized aggregate proof,
which includes its deferred bytecode claim. Both exclude the signer list.

On this VM, RCS used 31.6% less proving time than the website revision and
34.4% less than upstream. RCS committed 15,702,684 words for the leaf and
17,581,330 for the root. Both stock revisions committed 28,573,696 and
70,778,880 words respectively.

| RCS stage | Witness generation (ms) | Packing (ms) | Proving (ms) |
| :-------- | ----------------------: | -----------: | -----------: |
| XMSS leaf | 9.7 | 30.4 | 444.7 |
| Recursive root | 89.4 | 25.3 | 593.4 |

The phase medians are computed independently. All three runs used the same
20,800 upstream signer records. Their SHA-256 digest was
`e84c44e75442de85d177d97bc9b7f7f6fd64c8d8809f604df0b46c1c51947dd4`.

```sh
python3 scripts/bench_aggregate.py --output .local/xmss-one-layer-run
```

The driver generates the signer records once, checks the claims and proofs
at both levels, and records timings, the CPU mask and signer digest in the
output directory. It also reports RCS witness generation and packing
separately. [Comparison driver](scripts/bench_aggregate.py) ·
[Website revision](https://github.com/leanEthereum/leanVM/commit/2af6d8f490ec198bed25d87948c89bd896b87832) ·
[Upstream base](https://github.com/leanEthereum/leanVM/commit/5e77be1c5fc2d4dbade2092993260b10bae593ae)

## Historical two-layer XMSS benchmark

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
A verifier-only application uses `rcs::programs::xmss_1_layer::verifier()` to prepare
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
