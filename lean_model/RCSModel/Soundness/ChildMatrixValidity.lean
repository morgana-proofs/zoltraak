module

public import RCSModel.Soundness.ChildNativeReplay
public import RCSModel.Recursive.Partition

/-! A child whose batched matrix targets are correct verifies natively on
its submitted proof. Its inherited tensor and Keccak evaluations decide
the child's carried public claims at their original points. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakReplay

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile
open RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics RCSModel.Recursive

theorem valid_native_child (key : Standalone.Key) (admissible : key.admissible=true)
    (child : FoldChild) (shape : child.WellFormed key.toShape)
    (valid : ValidChild key.toShape (programEntries key) KeccakMatrix.entries child) :
    NativeValidChild key child := by
  simp only [ValidChild,actualValues,FoldChild.values,List.cons_append,List.nil_append,List.cons.injEq] at valid
  have ht := valid.1
  have hk := valid.2.2.1
  rw [← shape.2.2.1,contraction_eq_evaluate,admissible_matrix key admissible _ shape.2.2.1] at ht
  rw [← shape.2.2.2.1,contraction_eq_evaluate,keccak_evaluate _ shape.2.2.2.1] at hk
  exact ⟨shape,ht.symm,valid.2.1.symm.trans
    (admissible_freshValue key admissible _ (dimensions_of_wellFormed _ _ shape)).symm,hk.symm,
    fun q h ↦ (List.map_inj_left.mp valid.2.2.2 q h).symm⟩

/-- Consequence of validating exactly the input child of the batched
accumulator. It applies pointwise to every permutation used by the model. -/
theorem child_open_verified (π : KeccakState → KeccakState) {key : Standalone.Key}
    (admissible : key.admissible=true) (c : Child key) (o : FoldChild)
    (opened : c.openWith (m := Id) π = some o) (shape : o.WellFormed key.toShape)
    (valid : ValidChild key.toShape (programEntries key) KeccakMatrix.entries o) :
    Standalone.verifyWith (m := Id) π ⟨key,c.statement,c.header⟩ c.proof = true ∧
      Decides key (carried key.programId c.publicData.carried) := by
  have ok := valid_native_child key admissible o shape valid
  unfold Child.openWith at opened
  split at opened
  · contradiction
  · let s : Standalone.Layout := ⟨key,c.statement,c.header⟩
    cases result : Standalone.deferWith (m := Id) π s c.proof c.advice with
    | none =>
      simp only [Bind.bind] at opened
      rw [result] at opened
      contradiction
    | some obs =>
      simp only [Bind.bind] at opened
      rw [result] at opened
      change some (⟨carried key.programId c.publicData.carried, obs.tensor, obs.keccak⟩ : FoldChild)=some o at opened
      obtain rfl := Option.some.inj opened
      exact ⟨defer_implies_verify π s c.proof c.advice obs result ok.2.2.2.2 ok.2.2.1.symm,
        ok.1.1,ok.1.2.2.1,ok.1.2.2.2.1,ok.2.1,ok.2.2.2.1⟩

end RCSModel.Soundness.KeccakReplay
end
