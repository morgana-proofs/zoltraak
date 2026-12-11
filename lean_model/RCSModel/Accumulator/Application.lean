module

public import RCSModel.Accumulator.SharedPermutation
public import RCSModel.Accumulator.ReturnedClaims

/-! Prepared-key formulation of the accumulation experiment. Inputs are the
actual matrix/round functionals; the output pair is checked with the deployed
native matrix evaluators. The universal tensor implementation is eliminated
from the public bad-event predicate. -/
@[expose] public section
namespace RCSModel.Accumulator.NativeRom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Rom LeanVM.Protocol.KeccakGkr LeanVM.Rpm OracleComp OracleSpec
open PublicPrefix TensorSemantics
open scoped ENNReal

def keyValues (key : Standalone.Key) (child : FoldChild) : List E :=
  [key.matrix child.inherited.tensor.point,key.freshValue child.fresh,
    Standalone.roundMatrix child.inherited.keccakPoint] ++
      child.keccak.map fun q => contraction RCSModel.Soundness.KeccakMatrix.entries matrixBits q.weight

def keyInputErrors (key : Standalone.Key) (children : List FoldChild)
    (index : Fin (claimedValues children).length) : E :=
  (claimedValues children).getD index 0-(children.flatMap (keyValues key)).getD index 0

def KeyWrong (key : Standalone.Key) (children : List FoldChild) : Prop :=
  ∃ index, keyInputErrors key children index ≠ 0

theorem actualValues_eq_keyValues (key : Standalone.Key) (valid : key.admissible = true)
    (child : FoldChild) (well : child.WellFormed key.toShape) :
    actualValues key.toShape (programEntries key) RCSModel.Soundness.KeccakMatrix.entries child = keyValues key child := by
  have tensor := well.2.2.1
  have keccak := well.2.2.2.1
  have tensor_eq : contraction (programEntries key) key.toShape.tensorBits
      (LeanVM.Protocol.Verifier.eqEval child.inherited.tensor.point) = key.matrix child.inherited.tensor.point := by
    rw [← tensor,contraction_eq_evaluate,admissible_matrix key valid _ tensor]
  have keccak_eq : contraction RCSModel.Soundness.KeccakMatrix.entries matrixBits
      (LeanVM.Protocol.Verifier.eqEval child.inherited.keccakPoint) = Standalone.roundMatrix child.inherited.keccakPoint := by
    rw [← keccak,contraction_eq_evaluate,keccak_evaluate _ keccak]
  unfold actualValues keyValues
  rw [tensor_eq,keccak_eq,← admissible_freshValue key valid child.fresh (dimensions_of_wellFormed _ _ well)]

theorem keyInputErrors_eq (key : Standalone.Key) (valid : key.admissible = true) (children : List FoldChild)
    (well : ∀ child ∈ children, child.WellFormed key.toShape) (index : Fin (claimedValues children).length) :
    keyInputErrors key children index = inputErrors key.toShape (programEntries key)
      RCSModel.Soundness.KeccakMatrix.entries children index := by
  have equal : trueValues key.toShape (programEntries key) RCSModel.Soundness.KeccakMatrix.entries children =
      children.flatMap (keyValues key) := by
    unfold trueValues
    apply congrArg List.flatten
    apply List.map_congr_left
    intro child member
    exact actualValues_eq_keyValues key valid child (well child member)
  simp only [keyInputErrors,inputErrors,equal]

theorem keyWrong_iff (key : Standalone.Key) (valid : key.admissible = true) (children : List FoldChild)
    (well : ∀ child ∈ children, child.WellFormed key.toShape) :
    KeyWrong key children ↔ Wrong key.toShape (programEntries key) RCSModel.Soundness.KeccakMatrix.entries children := by
  simp only [KeyWrong,Wrong,keyInputErrors_eq key valid children well]

/-- Prepared-key shared-permutation accumulation soundness. Both the incoming
bad event and the final deferred pair decision use the actual key evaluators. -/
theorem key_shared_permutation_soundness (key : Standalone.Key) (valid : key.admissible = true)
    (adversary : OracleComp Common.RandomPermutationOracles (Children key.toShape × Proof))
    (QA : Nat) (hA : Common.QueryCostAtMost adversary Common.permutationCallCost QA) (QV QP : Nat)
    (hV : ∀ z, IsTotalQueryBound (keyVerifier key z) QV)
    (hP : ∀ z, Common.QueryCostAtMost (keyVerifier key z) hashBlocks QP) :
    Pr{let result ← runAdversaryThen adversary (keyVerifier key)}[
      result.1.2 = true ∧ KeyWrong key result.1.1.1.val] ≤
      (QA+QV : Nat)*(errE 2+failBound (FoldSeed.seeds key.toShape) (QA+QV)) + rpmError (QA+QP) := by
  have programs : keyVerifier key = verifier key.toShape (programEntries key) RCSModel.Soundness.KeccakMatrix.entries :=
    funext (keyVerifier_eq key valid)
  have event : (fun result : ((Children key.toShape × Proof) × Bool) × PermutationTranscript =>
      result.1.2 = true ∧ KeyWrong key result.1.1.1.val) =
      (fun result => result.1.2 = true ∧ Wrong key.toShape (programEntries key)
        RCSModel.Soundness.KeccakMatrix.entries result.1.1.1.val) := by
    funext result
    exact propext (and_congr Iff.rfl (keyWrong_iff key valid _ result.1.1.1.property.2))
  change prEvent ((fun result => result.1.2 = true ∧ KeyWrong key result.1.1.1.val) <$>
    runAdversaryThen adversary (keyVerifier key)) ≤ _
  rw [programs] at hV hP ⊢
  rw [event]
  exact shared_permutation_soundness key.toShape (programEntries key) RCSModel.Soundness.KeccakMatrix.entries
    adversary QA hA QV QP hV hP

end RCSModel.Accumulator.NativeRom
end
