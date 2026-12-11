module

public import RCSModel.Soundness.ComponentColumns

/-! A native or Boolean constraint row in the exported matrix reads the
same recovered word frame, including its affine constant. -/
@[expose] public section
namespace RCSModel.Soundness.GateCube

open LeanVM.Parameters Extraction.PermCS Extraction.PermCS.NativeAgreement
open R1CSKeccakPermCS Tiling

private theorem native_read (id side row : Nat) (f : NativeForm) (a b : Nat → E)
    (eq : ∀ term ∈ f.terms.toList, a term.1=b term.1) :
    ((lowerNativeForm id side row f).map (sparseValue a)).sum =
    ((lowerNativeForm id side row f).map (sparseValue b)).sum := by
  simp only [lowerNativeForm,List.map_append,List.sum_append,emit_eval,Option.elim_none]
  apply congrArg (_ + ·)
  rw [flat_sum,flat_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,v⟩ mem
  simp only [emit_eval,Option.elim_some,eq (i,v) mem]

private theorem boolean_read (id side row : Nat) (f : BitForm) (a b : Nat → E)
    (eq : ∀ i ∈ f.terms.toList, a i=b i) :
    ((lowerBooleanForm id side row f).map (sparseValue a)).sum =
    ((lowerBooleanForm id side row f).map (sparseValue b)).sum := by
  have tail : ((f.terms.toList.flatMap fun j ↦ emit id (3+side) row (some j) 1).map
      (sparseValue a)).sum = ((f.terms.toList.flatMap fun j ↦ emit id (3+side) row (some j) 1).map (sparseValue b)).sum := by
    rw [flat_sum,flat_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j mem
    simp [emit_eval,eq j mem]
  cases flag : f.constant <;> simp [lowerBooleanForm,flag,emit_eval,tail]

variable {source : CheckedProgram} {s : Standalone.Layout}
  (cert : Certificate source s.key) (valid : s.valid=true) (key : s.key.admissible=true)
  (c : R1cs) (l : Standalone.Component) (y : Fin (2^s.header.instanceBits.toNat)) (z : Fin (2^s.key.componentBits))
  (kind : source.data.components[z.val]?=some (.r1cs c)) (keyAt : s.key.components[z.val]?=some l)
  (w : Nat → UInt64) (good : c.WellFormed source.data.config) (side : Fin 3)

theorem native_operand (r : Fin c.native.size) :
    ((lowerNativeForm z side r ((c.native[r]).getD side {})).map (sparseValue (scalar s w y z))).sum =
      (c.nativeMatrix side).eval (componentFrame s c w y z).toField r := by
  rw [← nativeEntries_eval c side z r]
  change _ = ((lowerNativeForm z side r ((c.native[r]).getD side {})).map
    (sparseValue (readNative c.bitWords (wordsOfFrame (frameOfWords (componentWords s c w y z)))))).sum
  rw [wordsOfFrame_frameOfWords]
  apply native_read
  exact fun term mem ↦ scalar_as_native cert valid key c l y z kind keyAt w term.1
    (nativeRow_columns good r side term mem) good.2.2.2.1

theorem boolean_operand (r : Fin c.boolean.size) :
    ((lowerBooleanForm z side r ((c.boolean[r]).getD side {})).map (sparseValue (scalar s w y z))).sum =
      embedF2 ((c.booleanMatrix side).eval (componentFrame s c w y z) r) := by
  rw [← boolean_entries c good (componentWords s c w y z) z side r]
  apply boolean_read
  intro j member
  have validRows := good.2.2.2.2.2.1
  simp only [Array.all_eq_true',Bool.and_eq_true,beq_iff_eq] at validRows
  have validRow := validRows c.boolean[r] (Array.getElem_mem r.isLt)
  have hs : side.val < c.boolean[r].size := by rw [validRow.1]; exact side.isLt
  have form := validRow.2 _ (Array.getElem_mem hs)
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hs,Option.getD_some] at member
  simp only [BitForm.valid,Array.all_eq_true',Bool.and_eq_true,decide_eq_true_eq] at form
  have left := (form j (Array.mem_toList_iff.mp member)).1
  have bound := good.2.2.2.1
  exact scalar_as_native cert valid key c l y z kind keyAt w j (by omega) bound

end RCSModel.Soundness.GateCube
end
