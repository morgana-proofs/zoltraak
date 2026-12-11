# XMSS semantic layer

This directory models the deployed single-tree XMSS variant: a height-32 Merkle
tree, 64 base-four WOTS+C digits, checksum 133, and the pinned scheme's domain
separation and Keccak primitives.

- `Specification.lean` states acceptance as the checksum and recovered-root
  equations. `verifyWithKeccak_iff` proves equivalence to the pinned
  `Statement.LeanXmss` verifier in both directions.
- `Control.lean` proves packed-address and dispatch identities. The checksum
  fixes the chain hash count at 59, hence 100 permutations per valid signature.
- `Gates.lean` and `BooleanRows.lean` connect Boolean product equations to the
  word operations used for masking, selecting and gated equality.
- `Production.lean` describes the actual terminal components at IDs 2, 7 and 12.
  `certifyControls` checks full descriptor equality against a decoded artifact;
  the resulting certificate supplies explicit identities. The row proofs hold
  for arbitrary satisfying frames, independently of the witness generator.
- `Ports.lean` proves consequences of their actual local permutation relations:
  batch termination receives count zero and terminal chain/path calls return
  their input digest unchanged.
- `Bindings.lean` proves cross-call word equalities from a shared satisfying frame.
  `AffineBits.lean` identifies actual affine-port field evaluation with F2 bit
  evaluation and polynomial-basis packing.
- `Dispatch.lean`, `Chains.lean`, `WotsEntry.lean`, `WotsTerminal.lean`,
  `Sponges.lean`, and `Formatters.lean` check additional production descriptors
  and prove selected gate, routing, checksum, return and padding properties.
  `Certificates.certifySubset` checks seventeen complete descriptors against the
  actual decoded XMSS artifact. `abstract_component_eq` transports each raw
  identity to the actual concrete program’s abstract local relation.
- `BatchEntry.lean` constrains root dispatch to IDs 1 or 2 and preserves the
  requested count and starting address. `AddRows.lean` interprets normalized
  sparse carry rows and composes the generic arithmetic theorem.
  `LoopAdditions.lean` checks all twelve addition slices in source components
  1, 9 and 11 and proves count, checksum and level equations with explicit
  operand-bit interpretation hypotheses. `ChecksumWords.lean` discharges those
  hypotheses for all nine WOTS checksum adders using the actual bounded frame
  slices, then telescopes them into one input-to-output checksum equation.
- `BatchController.lean` derives the complete batch-step word rule.
  `Controller.lean` composes such rules into a consecutive-claim execution.
  `HonestEntry.lean` and `HonestBatch.lean` construct satisfying production
  visits for every bounded honest entry and batch step; the latter checks all
  259 optimized rows against their canonical Boolean equations.
  `HonestPath.lean` similarly constructs actual path visits after checking all
  254 rows, deriving swap masks, next-level word and selector temporaries.
- `PathRule.lean` derives the path-step rule from actual source rows and ports:
  child ordering follows the authenticated index bit, the index shifts right,
  level increments within 1–32, compact hash headers and contexts agree, and
  hash/root results are forwarded correctly. `PathTarget.lean` binds the
  11/12 dispatch to the outgoing level bit; `pathStep_terminal_iff` proves
  that the terminal is selected exactly at next level 32.
- `SpongePermutation.lean` composes the short adapter with a matching valid
  exceptional child receipt. Its returned digest is the first two output lanes
  of the pinned Keccak permutation on the state in the emitted call.
  `StateStep.lean` proves the full sponge’s complete authenticated state
  transition: XOR the rate lanes, preserve capacity, and post all25 output lanes.
- `CallTrees.lean` supplies a generic bridge from finite call-only multiset
  balance to typed call derivations. It requires local-rule correctness and a
  strictly decreasing natural rank for calls. It does not require injective
  receipts and does not claim the trace itself is a tree.

## Program theorems

[ProgramSoundness](ProgramSoundness.lean) proves that every public key/message pair in an accepted concrete XMSS statement admits a signature accepted by the pinned byte-level verifier. The public list length is at most `2^64` so signer ROM addresses are distinct. [ProgramCertificate](ProgramCertificate.lean) checks the hypotheses against the exported matrices. Run `check-permcs --xmss` on the canonical export to check this certificate.

[PublicSignerRecovery](PublicSignerRecovery.lean) recovers the leaf index, randomizer, chain values and authentication path from the same trace. [LeafSpongeWalk](LeafSpongeWalk.lean) identifies the eight actual state transitions, starting at zero. [LeafHashSound](LeafHashSound.lean) proves they absorb the reference encoding of the 64 endpoints and produce the exact leaf passed to the Merkle path. These results apply to arbitrary satisfying assignments.

[EmptyCompleteness](EmptyCompleteness.lean) constructs the two-visit trace for an empty public batch. Constructing balanced traces for all signatures in a nonempty valid batch remains open. A completeness theorem must account for the 32-bit batch controller and the per-component bound. The shared Keccak component runs 100 times per valid signature.
