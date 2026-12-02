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
- primitives/field/ghash.rs uses upstream Flock GHASH arithmetic, including
  AVX-512 four-lane products, native wide unreduced dot accumulators, and
  architecture-selected pair folds. The eight-lane compatibility API uses these
  bulk operations where available. Per-lane unreduced outputs retain Flock's
  exact 256-bit scalar primitives. The B-specific SIMD reductions remain off.
- RCS adjacent folds call Flock's slice kernel. PCS/RCS adjacent product messages
  accumulate through Flock's native wide registers. The original 8-byte F128
  ABI needed by the K NTT is preserved; typed Flock slice views are used only
  after checking their stronger alignment, with a safe fallback otherwise.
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

Fixed-weight mixed dots can prepare the A weights' two K coordinates once.
The large K input then stays packed; only the final two sums are embedded in A.
This is an implementation of the same A-valued dot product, not a field-B
conversion or a different PCS. OOD and the opening's repeated low-table dots
use this representation. Batch K embeddings use the existing native BitFold
linear-map kernel. Native row-pair dots keep wide Flock accumulators live across
all rows before reducing their two message coefficients.

The Flock field path also batches both directions of the quadratic K-coordinate
basis map through BitFold, including deeper WHIR NTT views and lane projection.
Level-zero WHIR lane construction embeds 64 K words together and uses native
GHASH vector products, preserving the scalar folded-lane polynomial.

The verifier E wrapper has repr(C, align(16)) only under flock-field, retaining
ordered raw GHASH limbs c0/c1. Root RCS slice kernels use this explicit layout
for Flock bulk loads and stores. The verifier crate remains unsafe-free; the
default field representation and all serialized field values are unchanged.
