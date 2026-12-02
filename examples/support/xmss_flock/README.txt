# Pure Flock Keccak leanXMSS comparison

This backend proves the same leanXMSS signature relation and consumes exactly
those public keys, messages and private signature bytes used by the LeanVM
comparison. It is a direct circuit, whereas LeanVM executes an aggregation guest;
this is semantic equivalence, not identical constraints or identical witness size.

`circuit.rs` and `reference.rs` adapt the corresponding modules from
succinctlabs/flock revision `d5050a6baaccec3270c0609dd74c9f8d75dd5f24`,
licensed MIT OR Apache-2.0. Upstream's hash-independent signature gadgets are
reused directly from that revision. The upstream license texts are included in
`vendor/flock-core`.

Changes from upstream's BLAKE3 circuit:

- Keccak-256 with legacy Keccak padding, truncated to 16 bytes, throughout.
- Restored compact Keccak-f permutation gates from upstream c2d0c248 (before
  retirement 0f0d632), with the eight-way native witness generator and matrix-free
  transpose-recurrence lincheck. 42,560 useful bits per permutation.
- Small Boolean absorption/padding gates wire 64/80-byte hashes and all eight
  blocks of each 960-byte WOTS leaf. Both layers spend exactly 186 permutations.
- Chain receive/send bus ports are attached to absorption and address-update
  gates, with the permutation digest wired into the send tuple.
- Full 24-round theta/rho/pi/chi/iota constraints in each permutation.
- Same 58 two-bit digits, target sum 106, six trailing zero digits, 68 chain steps
  per layer, domain-separated addresses, two height-16 paths and private epoch.
- All public parameter, root and message words are public; no statement-hash mode.
- Flock Boolean C=Id lowering, wiring, tuple bus, union prover/verifier and its
  Ligerito Fast PCS. No Zoltraak proof, RCS permutation, claims adapter or WHIR.
- Full-height committed padding rows are explicitly cleared by each slot driver;
  leaving them dirty is incompatible with this commitment layout.
- Separate Fiat–Shamir domain. Flock's normal Fast configuration and grinding
  remain enabled; no insecure challenger or weakened query schedule.

The permutation packer and constraint walker are restored optimized upstream
implementations. Intermediate Keccak states are implicit; only input/output and
chi products are committed. Only the small absorption and address-update gates
use the Boolean DSL walker. The upstream layout heuristic is retained unchanged.
The XMSS circuit uses one permutation per block; the standalone benchmark also
compares upstream's three-per-block encoder (adapted from RowMajor to BatchMajor).

Build using the repository's Rust toolchain:

```sh
RUSTFLAGS='-C target-cpu=native' cargo build --release --offline --locked \
  --features leanvm-comparison,flock-comparison,profile-verifier --example xmss --example keccak_flock -j 1
python3 scripts/bench_xmss.py --output .local/xmss-comparison \
  --counts 16 --threads 1 8 --fixtures 16 --repeats 3
```

The script defaults to `rcs leanvm flock`; `--backends rcs leanvm` retains the
previous two-backend comparison. `flock-comparison` does not enable the main
`flock` feature: the RCS and LeanVM backends retain their original arithmetic.

All proving pools are capped at the requested worker count. Verification uses a
one-thread pool with lincheck pool hopping disabled. One warmup proof is verified;
every timed repetition must have exactly the same bytes, and the comparison
runner checks proof hashes across thread counts and fixture hashes across backends.
Fixtures, compilation, final serialization and verification are excluded from
`total_ms`, consistently with the existing comparison. `witness_ms` and
`prove_ms` split that total; the latter includes Flock's commitment and opening.

RCS/LeanVM use their existing 125-bit parameters. Flock uses the upstream Fast
strict configuration's 128-bit component targets (not an assertion of an identical
overall soundness bound). The runner records this distinction.

Native permutation-only benchmark (both encoders, all proofs verified):

  python3 scripts/bench_keccak_flock.py --output .local/keccak-native \
    --counts 186 2976 --threads 1 8 --fixtures 16 --repeats 3

Each count corresponds to the hash count of 1 or 16 leanXMSS signatures. This
benchmark proves a private permutation table; the XMSS benchmark additionally
checks the signature relation and binds the public keys/messages. Report them
separately. Both scripts record peak RSS and CPU usage and reject runs with swap
activity. Existing occupied swap is permitted; active swapping invalidates timing.
