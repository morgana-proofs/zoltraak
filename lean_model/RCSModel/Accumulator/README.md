# Accumulator model

The model uses the pinned `VerifierProgram`, extension field, scalar byte reader,
compressed quadratic format and transcript interpreter. `Protocol.lean` is the
actual fold protocol: one coefficient per input scalar, one joint sumcheck, and
one deferred point claim each for the program tensor T and the Keccak matrix K.

The algebraic chain is proved:

- `Sparse`, `TensorSemantics`: low-bit-first sparse multilinear tensor semantics,
  derived coordinate-affine polynomials, and cube reproduction.
- `WeightSemantics`, `JointSemantics`: actual native/Boolean/port/component/chi
  weights, disjoint coordinate slices, zero padding, and the joint degree-two
  certificate. Degree is constructed from the implementation, not assumed.
- `Targets`, `BatchTargets`: the cube sum is exactly one dot product of all
  incoming semantic claim values. Incoming inherited claims evaluate T/K at
  their supplied points; fresh claims use the actual matrix functionals.
- `ProgramTensor`, `FreshTensor`, `Concrete`: equivalence with the deployed
  universal matrix, optimized fresh evaluator and fixed Keccak matrix.
  Key bounds follow from the native key validator.
- `Batching`, `Interactive`, `IdealGame`: arbitrary adaptive interactive prover
  soundness, including the full independently uniform coefficient vector, with
  error at most `1/|E| + 2d/|E|`, where `d = max(dim T, dim K)`. Honest
  completeness holds with probability one, and on every supported outcome.
- `ByteGame`: exact native two-scalar coefficient reads, final two scalar reads,
  EOF and valid output matrix claims reduce to the ideal interactive game.
- `Oracle`: exact equality between the deployed accumulator experiment and an
  oracle-query representation. The adversary, record hashes, transcript and
  proof checks use the same underlying permutation.
- `RomSpec`, `RomSampling`, `RomCertificate`, `ScalarProgram`, `RomFixed`: a
  constructed certificate in the pinned compiler calculus. For fixed child
  records, the pinned independent H/F random-function ROM theorem gives the
  query bound with local escape `2/|E|`; the initial whole coefficient group has
  escape `1/|E|`, without a factor for the number of claims.

Adaptive child selection is also proved. `PublicPrefix`, `ChildHeader` and
`Universal` place the deterministic child-record parser before the residual
verifier; these are virtual public reads and add no runtime proof bytes.
`PublicSpec`, `UniversalCertificate` and `UniversalRom` construct one certificate
for every well-formed child selection. `FoldSeed`, `FoldSeedRefs`, `HashChain`,
`RecordBinding` and `ActualSeeds` prove all pinned `Seeds` laws for the actual
record/hash-link chain, including binding and the exact byte references at
8 and 40. `actual_seeds_adaptive_rom_soundness` therefore has no fixed-record,
caller-supplied seed-family or binding premise.

`InputRelabel` and `DuplexTransport` finish the native-lane transport. The
first is an exact joint distribution identity preserving the complete warm
oracle cache. The second proves scalar transcript agreement on no-failure
logs, including exact proof EOF. The compiler potential already covers
zero-capacity permutation answers, so no new probability term is necessary.
`NativeRom.native_adaptive_rom_soundness` establishes the native independent
H/F random-function bound, with the actual byte encoding and lane order:

`(QA + QV) * (2/|E| + 7*(QA + QV)/2^256)`.

`Duplex.native_verifier_duplex` proves the discipline needed by the pinned
shared-permutation transfer. The initial seed has zero capacity
**deterministically**, which is explicitly allowed; subsequent direct calls
retain the capacity of a prior answer. Header/record/link hashes remain hash
calls and their initial zero-capacity sponge blocks are handled by the hash
simulator. They are not discarded as random collisions.

`SharedPermutation.shared_permutation_soundness` applies
`LeanVM.Protocol.Rpm.Generic` to the actual accumulator. The final experiment
retains an external adversary with private coins and forward/inverse access
to the same permutation used by hashing and transcript execution. It adds
`(QA + QP)^2 / 2^508` to the bound above. `QA` bounds adversarial permutation
calls; `QV` bounds verifier H/F queries; `QP` bounds verifier permutation work,
charging every padded hash block. These ordinary resource bounds are explicit
theorem premises. No fixed-record, caller-supplied `Seeds`, matrix degree,
independent/shared-oracle transport or no-collision assumption remains.

`ReturnedClaims` proves the output decision equals the native prepared-key
evaluators using dimensions derived from the fold program.
`Application.key_shared_permutation_soundness` states the final result for an
admissible `Standalone.Key`, using native incoming matrix/round values in its
bad-event predicate. Children satisfy the API's dimensions and count bound.

For quantitative applications use `Domain.key_shared_permutation_soundness`.
It restricts the adversary to an arbitrary subtype of allowed child lists and
requires verifier budgets only there. `BoundedFanIn` and `FixedFanIn`, with
`bounded_fanIn_soundness` and `fixed_fanIn_soundness`, specialize to a bounded
or exact fan-in. The unrestricted theorem's budgets quantify over every
well-formed child list and therefore cannot use a two-child budget. The
domain restriction changes no runtime bytes or verifier instructions.

The principal theorem axiom audits report only Lean's standard `propext`,
`Classical.choice` and `Quot.sound`; these modules contain no `sorry` or added
axioms.
