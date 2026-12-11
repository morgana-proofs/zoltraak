module

public import ArkLib.Data.MvPolynomial.Multilinear
public import ArkLib.ProofSystem.ConstraintSystem.MemoryChecking
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Multiset.Basic
public import RCSModel.AbstractPermCS
public import RCSModel.R1CSKeccakPermCS
public import RCSModel.Verifier.Program

public import RCSModel.Standalone.Execution
public import RCSModel.Accumulator.ArkLib
public import RCSModel.Accumulator.Bounds
public import RCSModel.Accumulator.Correctness
public import RCSModel.Accumulator.Cube
public import RCSModel.Accumulator.ProgramTensor
public import RCSModel.Accumulator.FreshTensor
public import RCSModel.Accumulator.BatchTargets
public import RCSModel.Accumulator.ByteGame
public import RCSModel.Accumulator.Domain
public import RCSModel.Accumulator.RomFixed
public import RCSModel.Accumulator.JointSemantics
public import RCSModel.Extraction.Pins
public import RCSModel.Extraction.PortLowering
public import RCSModel.Extraction.ComponentRelation
public import RCSModel.Extraction.NativeRows
public import RCSModel.XMSS.Specification
public import RCSModel.XMSS.CallTrees
public import RCSModel.XMSS.Ports
public import RCSModel.XMSS.Dispatch
public import RCSModel.XMSS.Certificates
public import RCSModel.XMSS.HonestBatch
public import RCSModel.XMSS.HonestPath
public import RCSModel.XMSS.PathRule
public import RCSModel.XMSS.ChecksumWords
public import RCSModel.XMSS.StateStep
public import RCSModel.XMSS.ShortLanes
public import RCSModel.XMSS.ShortBlockWords
public import RCSModel.XMSS.ShortChain
public import RCSModel.XMSS.ProgramSoundness
public import RCSModel.XMSS.EmptyCompleteness
public import RCSModel.XMSS.TaggedTrace
public import RCSModel.Recursive.ComponentsSingleton
public import RCSModel.Recursive.ComponentsHeaderSignerHash
public import RCSModel.Recursive.ComponentsHeaderPath
public import RCSModel.Recursive.ComponentsFoldNative
public import RCSModel.Recursive.ComponentsFoldTrace
public import RCSModel.Recursive.Arithmetic
public import RCSModel.Recursive.Induction
public import RCSModel.Recursive.Neutral
public import RCSModel.Soundness.Game
public import RCSModel.Soundness.CompiledTrace
public import RCSModel.Soundness.Boundary
public import RCSModel.Soundness.TraceBalance
public import RCSModel.Soundness.Execution
public import RCSModel.Soundness.KeccakMatrix
public import RCSModel.Soundness.KeccakPermutation
public import RCSModel.Soundness.KeccakStates
public import RCSModel.Soundness.KeyShape
public import RCSModel.Soundness.Support
public import RCSModel.Soundness.OracleExecution
public import RCSModel.Soundness.Permutation
public import RCSModel.Soundness.ProductLayer
public import RCSModel.Soundness.RingSwitch
public import RCSModel.Soundness.RMFE
public import RCSModel.Soundness.SharedRound
public import RCSModel.Soundness.SharedCertificate
public import RCSModel.Soundness.KeccakRound
public import RCSModel.Soundness.KeccakDeferred
public import RCSModel.Soundness.KeccakFrame
public import RCSModel.Soundness.KeccakSharedSlot
public import RCSModel.Soundness.KeccakEndpointQuery
public import RCSModel.Soundness.KeccakFirstQuery
public import RCSModel.Soundness.KeccakPrefix
public import RCSModel.Soundness.KeccakPrefixDispatch
public import RCSModel.Soundness.KeccakCoupledSlots
public import RCSModel.Soundness.KeccakCoupledBase
public import RCSModel.Soundness.KeccakBase
public import RCSModel.Soundness.KeccakMoves
public import RCSModel.Soundness.KeccakReceiptChannel
public import RCSModel.Soundness.ChildMatrixValidity
public import RCSModel.Soundness.RmfeRows
public import RCSModel.Soundness.PackedInitial
public import RCSModel.Soundness.ScheduledFrontier
public import RCSModel.Soundness.GatePadding
public import RCSModel.Soundness.ComponentColumns
public import RCSModel.Soundness.CandidateProduct
public import RCSModel.Soundness.ProductWalk
public import RCSModel.Soundness.Tiling
public import RCSModel.Soundness.TileAddresses
public import RCSModel.Soundness.FrameRead
public import RCSModel.Soundness.GateChannels
public import RCSModel.Soundness.OpeningWeight
public import RCSModel.Soundness.Zerocheck

/-!
# RCS models

* `AbstractPermCS` defines trace and message-balance semantics. `R1CSKeccakPermCS`
  interprets Boolean and native affine gates, ports, and callable Keccak in this relation.
* `Standalone.verifyWith` checks a proof over a supplied Keccak permutation. The child API
  `Standalone.deferWith` returns the authenticated tensor obligation and round obligations.
* `Accumulator.runFoldWith` combines all incoming obligations in one sumcheck.
* `Extraction.PermCS` reads matrix artifacts. `XMSS` relates concrete component checks to
  application semantics. `Recursive.Node` specifies the partition walk and child folding.
* `Soundness.executionGame` is the full adaptive experiment. The local theorems under
  `Soundness` and `Accumulator` describe the steps already justified algebraically.
* `Verifier.Program` is the separate instruction interpreter used by the older verifier exporter.

See the project README in this directory for build commands and outstanding theorem boundaries.
-/
