module

public import RCSModel.Accumulator.IdealGame
public import RCSModel.Accumulator.FreshTensor
public import RCSModel.Soundness.KeyShape
public import RCSModel.Soundness.KeccakMatrix

/-! Instantiation with the exact standalone program key and Keccak matrix. -/
@[expose] public section
namespace RCSModel.Accumulator.TensorSemantics

open LeanVM.Parameters LeanVM.Protocol.Verifier

theorem admissible_entryBounds (key : Standalone.Key) (ok : key.admissible = true) : EntryBounds key :=
  RCSModel.Soundness.KeyShape.admissible_entries key ok

theorem admissible_selectorBounds (key : Standalone.Key) (ok : key.admissible = true) : EntrySelectorBounds key :=
  RCSModel.Soundness.KeyShape.selector_bounds key ok

theorem admissible_width (key : Standalone.Key) (ok : key.admissible = true) :
    log2Ceil key.tupleWords+key.slotBits ≤ key.outputBits := by
  simp only [Standalone.Key.admissible,Bool.and_eq_true,decide_eq_true_eq] at ok
  have width := ok.1.1.1.2
  omega

theorem admissible_freshValue (key : Standalone.Key) (ok : key.admissible = true)
    (q : TensorClaim) (dimensions : TensorDimensions key.toShape q) :
    key.freshValue q = contraction (programEntries key) key.tensorBits (q.weight key.toShape) :=
  freshValue_eq_contraction key q dimensions (admissible_entryBounds key ok)
    (admissible_selectorBounds key ok) (admissible_width key ok)

theorem admissible_matrix (key : Standalone.Key) (ok : key.admissible = true)
    (point : List E) (length : point.length = key.tensorBits) :
    evaluate (programEntries key) point = key.matrix point :=
  program_evaluate key (admissible_entryBounds key ok) point length

theorem keccak_evaluate (point : List E) (length : point.length = matrixBits) :
    evaluate RCSModel.Soundness.KeccakMatrix.entries point = Standalone.roundMatrix point := by
  have output : (point.take 11).length = 11 := by simp only [List.length_take,length,matrixBits,wireBits]; decide
  have input : (point.drop 11).length = 11 := by simp only [List.length_drop,length,matrixBits,wireBits]
  simpa only [List.take_append_drop] using
    RCSModel.Soundness.KeccakMatrix.sparse_evaluate (point.take 11) (point.drop 11) output input

theorem dimensions_of_wellFormed (s : Shape) (child : FoldChild) (well : child.WellFormed s) :
    TensorDimensions s child.fresh :=
  ⟨well.2.2.2.2.1,well.2.2.2.2.2.1,well.2.2.2.2.2.2.1,well.2.2.2.2.2.2.2.1,
    well.2.2.2.2.2.2.2.2.2.1,well.2.2.2.2.2.2.2.2.2.2.1,well.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Incoming claims stated with the deployed native evaluators, including the
optimized fresh lookup. Round claims are the corresponding K functionals. -/
def NativeValidChild (key : Standalone.Key) (child : FoldChild) : Prop :=
  child.WellFormed key.toShape ∧
  child.inherited.tensor.value = key.matrix child.inherited.tensor.point ∧
  child.fresh.value = key.freshValue child.fresh ∧
  child.inherited.keccakValue = Standalone.roundMatrix child.inherited.keccakPoint ∧
  ∀ q ∈ child.keccak, q.value = contraction RCSModel.Soundness.KeccakMatrix.entries matrixBits q.weight

theorem nativeValidChild_valid (key : Standalone.Key) (ok : key.admissible = true)
    (child : FoldChild) (valid : NativeValidChild key child) :
    ValidChild key.toShape (programEntries key) RCSModel.Soundness.KeccakMatrix.entries child := by
  apply validChild_of_claims
  · exact valid.1.2.2.1
  · exact valid.1.2.2.2.1
  · rw [admissible_matrix key ok _ valid.1.2.2.1]
    exact valid.2.1
  · rw [← admissible_freshValue key ok child.fresh (dimensions_of_wellFormed _ _ valid.1)]
    exact valid.2.2.1
  · rw [keccak_evaluate _ valid.1.2.2.2.1]
    exact valid.2.2.2.1
  · exact valid.2.2.2.2

end RCSModel.Accumulator.TensorSemantics
end
