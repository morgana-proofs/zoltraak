module

public import RCSModel.Extraction.NativeAgreement
public import LeanVM.Parameters.Field

/-! The mixed port compiler packs all output bits depending on one Boolean
input into a machine-word coefficient. These are the source affine matrix's
coefficients, including constants and repeated input indices. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS.NativeAgreement

open RCSModel.R1CSKeccakPermCS LeanVM.Parameters

private theorem embed_xor (a b : Nat) :
    word_to_F128 (a ^^^ b).toUInt64 = word_to_F128 a.toUInt64 + word_to_F128 b.toUInt64 := by
  change ofK (K.ofBits (a ^^^ b)) = ofK (K.ofBits a) + ofK (K.ofBits b)
  rw [K.ofBits_xor,ofK_add]

private theorem mask_fold (xs : List (BitForm × Nat)) (on : BitForm → Bool) (acc : Nat) :
    word_to_F128 (xs.foldl (fun m (row,b) ↦ if on row then m ^^^ (2^b) else m) acc).toUInt64 =
    word_to_F128 acc.toUInt64 + (xs.map (fun (row,b) ↦ if on row then basis b else 0)).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨row,b⟩ := x
    cases h : on row <;> simp only [List.foldl_cons,List.map_cons,List.sum_cons,h,
      Bool.false_eq_true,ite_false,ite_true,zero_add,ih,embed_xor,basis,add_assoc]

theorem constant_exact (word : PortWord) :
    word_to_F128 (constant word).toUInt64 = word.affineConstant := by
  cases word with
  | witness source => rfl
  | constant value => rfl
  | affine rows =>
    simpa only [constant,PortWord.affineConstant,Nat.xor_eq,show word_to_F128 (0 : Nat).toUInt64 = 0 from rfl,zero_add] using
      mask_fold rows.toList.zipIdx BitForm.constant 0

theorem columnMask_exact (rows : Array BitForm) (column : Nat) :
    word_to_F128 (columnMask rows column).toUInt64 = (PortWord.affine rows).linear column := by
  simpa only [columnMask,PortWord.linear,Nat.xor_eq,decide_eq_true_eq,show word_to_F128 (0 : Nat).toUInt64 = 0 from rfl,zero_add] using
    mask_fold rows.toList.zipIdx (fun row ↦ decide (row.terms.toList.count column % 2 = 1)) 0

/-- The compiler promotes a word to a packed read only if all 64 column
coefficients are exactly their polynomial-basis weights. -/
theorem whole_columns {rows : Array BitForm} {source : Nat}
    (promoted : ((List.range 64).map (fun b ↦ columnMask rows (64*source+b))).zipIdx.all
      (fun (mask,b) ↦ mask == 2^b) = true) (bit : Fin 64) :
    (PortWord.affine rows).linear (64*source+bit.val) = basis bit.val := by
  let masks := (List.range 64).map fun b ↦ columnMask rows (64*source+b)
  have bound : bit.val < masks.length := by simp [masks]
  have mem : (masks[bit.val],bit.val) ∈ masks.zipIdx := by
    simp [List.mem_zipIdx_iff_getElem?,bound]
  have h := List.all_eq_true.mp promoted _ mem
  simp only [beq_iff_eq] at h
  rw [← columnMask_exact]
  change word_to_F128 (columnMask rows (64*source+bit.val)).toUInt64 =
    word_to_F128 (2^bit.val).toUInt64
  have mask : columnMask rows (64*source+bit.val) = 2^bit.val := by simpa [masks] using h
  rw [mask]

end RCSModel.Extraction.PermCS.NativeAgreement
