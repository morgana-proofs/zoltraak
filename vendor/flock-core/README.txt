Flock checks-only union entry point

Upstream: https://github.com/succinctlabs/flock
Revision: d5050a6baaccec3270c0609dd74c9f8d75dd5f24
Source: crates/flock-core/src and configs, with the local changes below.
Licenses: MIT OR Apache-2.0, retained alongside this file.

checks.rs extracts the Boolean union PIOP orchestration from
crates/flock-prover/src/prover.rs::prove_union_with_binding_zerocheck,
without its commitment, circuit wiring argument, ring switch, or PCS opening.
It accepts already generated Boolean witness rows and retained A*w/B*w,
assembles one BatchMajor union, and returns the upstream BooleanPiopProof
and its two upstream ZClaims. Verification discharges the union lincheck's
matrix assertion; it is not a deferred or unchecked verifier.

Registry entries describe walker geometry only. No A/B/C matrices are built;
actual relations are supplied via LincheckCircuit. The caller must bind the
full circuit relation and witness commitment before calling this API. The
checks entry point additionally binds dimensions, pin locations, and counts.
The shape-only registry digest is not used as a relation commitment.

The standalone manifest replaces workspace dependencies with the same pinned
Git packages and versions. The root Cargo patch selects this copy; all other
Flock packages remain at the pinned upstream revision.

The compact Keccak-f relation from Flock c2d0c2485a54f7b7694e19f4f59730ffde3405cf
is shared in src/keccak.rs. The restored flock-prover encoder reuses that walker
instead of keeping a second copy. RCS can declare this native relation explicitly;
its witness stores 42,560 useful bits, with no intermediate state slots.

prove_with_transpose_and_stripes additionally returns the already generated,
zero-padded lincheck stripes for subsequent witness contractions. The proof,
claims, transcript, pinning and verification are identical to prove_with_transpose.

Local changes: checks_grouped.rs concatenates identical relations into one
upstream union type and returns claims plus captured lincheck stripes. It adds
no new PIOP, matrix mode or PCS. The full relation identities and commitment
remain the caller's responsibility; grouping and counts are transcript-bound.
Native x86 lincheck kernels use Flock GHASH arithmetic in four lanes with
deferred reductions. A GFNI byte-column fold implements the same Boolean
linear contraction as the lookup kernel, skipping known zero row tails.
The round-one zerocheck conversion uses GFNI for its fixed public binary
linear map, followed by native GHASH scaling. The shared Keccak walker factors
theta transpose into column sums and caches public round constants. These
arithmetic changes preserve the relation and the existing proof transcript.

GroupedLayout::prove_capture additionally captures the existing canonical C
slice banks and pre-column-sumcheck lincheck row contraction. It returns the
64 exact bit-slice evaluations behind each of the two ZClaims. It does not
change the upstream proof, claims or transcript. Callers must authenticate
these claimed intermediates against their own commitment. Independent dense
bit-scan and capture/noncapture proof-byte tests cover this interface. The
GFNI conversion also supports the two masked C banks used for this capture.
