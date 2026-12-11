module

public import RCSModel.Extraction.PermCS

/-! Sparse Boolean affine forms and their embedding in the verifier field. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS

open RCSModel.R1CSKeccakPermCS

def embedF2 : ZMod 2 →+* F128 := ZMod.castHom (dvd_refl 2) F128

theorem embedF2_eq (a : ZMod 2) : embedF2 a = if a = 0 then 0 else 1 := by
  have cases : a = 0 ∨ a = 1 := by revert a; decide
  rcases cases with rfl | rfl <;> simp [embedF2]

theorem frame_embed {wires : Nat} (frame : Frame wires) (column : Fin wires) :
    frame.toField column = embedF2 (frame column) := (embedF2_eq _).symm

theorem embedF2_nat (n : Nat) :
    embedF2 (n : ZMod 2) = if n%2 = 1 then 1 else 0 := by
  have remainder : n%2 = 0 ∨ n%2 = 1 := by omega
  rw [← ZMod.natCast_mod n 2]
  rcases remainder with h | h <;> simp [h, embedF2]

def evalBitForm {wires : Nat} (form : BitForm) (frame : Frame wires) : ZMod 2 :=
  (∑ column, form.linear column.val * frame column) + form.affineConstant

private theorem accumulate_terms {wires : Nat} (columns : List (Fin wires)) (frame : Frame wires) :
    (∑ column, (((columns.map Fin.val).count column.val : Nat) : ZMod 2) * frame column) =
      (columns.map frame).sum := by
  induction columns with
  | nil => simp
  | cons head tail ih =>
    simp [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih,
      ← Fin.ext_iff, add_comm]

/-- Sparse Boolean affine rows evaluate the indicated bits, with multiplicity. -/
theorem evalBitForm_terms {wires : Nat} (columns : List (Fin wires)) (frame : Frame wires)
    (constant : Bool) :
    evalBitForm ⟨constant, (columns.map Fin.val).toArray⟩ frame =
      (columns.map frame).sum + if constant then 1 else 0 := by
  simp only [evalBitForm, BitForm.linear, BitForm.affineConstant]
  rw [accumulate_terms]

end RCSModel.Extraction.PermCS
