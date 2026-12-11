# ZoltraaK VM

This project uses a "circuits with branching" paradigm, which we call RCS (Recursive Constaint Systems) arithmetization. 
Read the [paper](./paper.pdf) for the high-level mathematical description of the protocol.

## Current layout

RCS proves executions of Boolean and native-word R1CS components with ordinary
calls, public read-once inputs, RAM, and one optional Keccak-f[1600] component.
The prover commits a single table of 64-bit words. The verifier checks the tiled
reduction on the bits of that table and opens it with LeanVM's ringswitch and WHIR.

The current XMSS program, `xmss_1_layer`, verifies a 1,556-byte signature
with one height-32 authentication path. It makes 100 Keccak-f calls per
signature. Compiled Rust witness kernels drive the batch and the signature
checks. All hashes use the native permutation and its round-12 midpoint.

## Single-layer XMSS aggregation benchmark

Each leaf proves 1,300 signatures at code rate 1/4. The root aggregates 16
distinct leaf proofs at rate 1/2, covering 20,800 signer/message pairs.
Run the comparison from the repository root with a fresh output directory.

```sh
python3 scripts/bench_aggregate.py --output .local/xmss-one-layer-run
```

RCS and both stock LeanVM revisions used the same signatures and 16 pinned
vCPUs (0–15) on a KVM guest exposing an Intel Core i9-13980HX. The table
shows medians from five warmed runs per prover. One leaf plus one root
estimates proving latency when the 16 leaves can run concurrently.

| Prover | Leaf (s) | Root (s) | One leaf + root (s) | Leaf proof (bytes) | Root proof (bytes) |
| :----- | -------: | -------: | ------------------: | -----------------: | -----------------: |
| RCS, compiled DSL | 0.485 | 0.710 | **1.195** | 218,401 | 271,937 |
| LeanVM website, `2af6d8f49` | 0.644 | 1.102 | 1.746 | 210,164 | 286,136 |
| LeanVM upstream, `5e77be1c` | 0.672 | 1.148 | 1.821 | 209,272 | 285,024 |

RCS proof sizes count the execution proof stream. Its header and deferred
claims travel separately. LeanVM sizes use its serialized aggregate proof,
which includes its deferred bytecode claim. Both exclude the signer list.

In our measurement, RCS used 31.6% less proving time than the website revision and
34.4% less than upstream. RCS committed 15,702,684 words for the leaf and
17,581,330 for the root. Both stock revisions committed 28,573,696 and
70,778,880 words respectively.

| RCS stage | Witness generation (ms) | Packing (ms) | Proving (ms) |
| :-------- | ----------------------: | -----------: | -----------: |
| XMSS leaf | 9.7 | 30.4 | 444.7 |
| Recursive root | 89.4 | 25.3 | 593.4 |

The driver verifies every timed proof against its signer/message pairs.
It writes the comparison to `summary.md`, individual samples to
`samples.jsonl`, and the CPU mask, revisions and signer digest to
`metadata.json` in the output directory. [Benchmark method and inputs](docs/xmss.txt) ·
[Comparison driver](scripts/bench_aggregate.py) ·
[Website revision](https://github.com/leanEthereum/leanVM/commit/2af6d8f490ec198bed25d87948c89bd896b87832) ·
[Upstream base](https://github.com/leanEthereum/leanVM/commit/5e77be1c5fc2d4dbade2092993260b10bae593ae)

## Build and check

```sh
cargo xtask codegen
cargo check --locked --no-default-features
RUSTFLAGS='-C target-cpu=native' cargo test --release --locked --all-features --all-targets
cargo run --release --locked --example xmss -- --count 1 --known-answers
cargo run --locked --no-default-features --example program_domain -- xmss_1_layer
```

The default `prover` feature enables witness generation and proof construction.
The verification key contains the recursive matrix graph and the program's
fixed dimensions and component layouts. Compile the XMSS key once and load
it in a verifier-only process with these commands.

```sh
cargo run --release --locked --no-default-features --example program_domain -- --emit-key xmss_1_layer > xmss.key.json
cargo run --release --locked --no-default-features --example program_domain -- --key xmss.key.json
```

In Rust, deserialize the key as `rcs::verifier::Program`, pass it to
`rcs::Verifier::new`, and call `verify(statement, header, proof)` for each batch.
Key loading validates the graph and binds it to the Fiat–Shamir domain.
Proofs and compiled witness modules created with the earlier sparse-key domain
need regenerating.
Rebuild cached proofs when switching WHIR proof encodings.

## Program organization

Define and bundle reusable components under `src/programs/`. Each benchmark
lives under `examples/<benchmark>/`. Its `program.rs` selects the registry and
entrypoint and attaches the generated witness kernels. Its `harness.rs` handles
fixtures, command-line options, and measurements. Its `main.rs` wires the two
together and is Cargo’s entrypoint for `cargo run --example <benchmark>`.

## Regenerate the witness generators

Run this command from a fresh checkout before building or testing, and again
after changing a component. It writes the gitignored crate to `.local/witness/`.
Cargo flags such as `--offline` can be passed to the script.

```sh
cargo xtask codegen
```

Generated kernels carry source-location comments. The recursive generated
module also contains the program ID used to check that it matches the prover.

Cargo compiles the generated witness crate when building a benchmark example.
Generated kernels use `zoltraak-witness-runtime` for the host
interface, scheduler, and register cache. The runtime has no default dependencies.
Enable `field` or `fast-field` when compiling generated kernels that use field
arithmetic.

The following tests verify XMSS and recursive proofs. The XMSS test compares
the compiled, interpreted, and grouped frame paths. The `bench` feature enables
benchmark examples and their allocator dependency.

```sh
RUSTFLAGS='-C target-cpu=native' cargo test --release --locked --features bench --test xmss_1_layer --test aggregate
```

## Documentation

- [Writing programs in the typed DSL](src/dsl/README.md)
- [Protocol and program interfaces](docs/protocol.txt)
- [XMSS signature dispatch, witness generation and benchmark method](docs/xmss.txt)
- [Kernel sources and licenses](src/kernels/UPSTREAM)

## License

RCS and `zoltraak-witness` are available under your choice of the MIT License
or the Apache License, Version 2.0. [MIT](LICENSE-MIT) · [Apache 2.0](LICENSE-APACHE)
