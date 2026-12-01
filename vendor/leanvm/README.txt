LeanVM field-A port

Upstream: https://github.com/morgana-proofs/leanVM
Revision: 43728bca6cfc589cff7c400f05775891d84f6ad0
Source directories:
  verifier/   <- crates/verifier/src
  primitives/ <- crates/experimental_prover/primitives/src
  pcs/        <- crates/experimental_prover/pcs/src

Cargo patches select these pinned sources. The flock-field feature is enabled
only by the root flock feature. Without it, the upstream challenge field and
SIMD kernels remain active. The standalone manifests replace workspace entries
with the same pinned dependencies; licenses are retained beside this file.

Field-A changes:
- verifier/field_a.rs defines the common K embedding into GHASH A and its
  quadratic K-coordinate view. No field-B isomorphism or claim conversion exists.
- verifier/field.rs uses upstream Flock arithmetic under flock-field. GEN is
  the embedded K generator, while challenge limbs use raw GHASH coordinates.
- primitives/field/ghash.rs supplies the same primitive API using Flock scalar
  arithmetic and genuine 256-bit unreduced accumulators. Portable eight-lane
  kernels are selected for this backend; the B-specific SIMD reductions are off.
- The PCS keeps its WHIR protocol, security parameters, K domain, encoding and
  Merkle commitments. Extended encodes/projections explicitly use K coefficients
  instead of treating GHASH limbs as K coefficients. The verifier decodes the
  same extended rows with the same coefficient basis.
- The K NTT keeps its native SIMD kernels. Its base-field reduction helper is
  available independently of the extension basis. A stable bit-isolation
  expression replaces one newer-library convenience call for test portability.

The root RCS retains master's radix-four product tree, common witness binding,
ring switch and jagged reduction. The feature selects A arithmetic throughout.
Flock's terminal evaluations enter the common binding as ordinary A-valued
Boolean witness functionals.
