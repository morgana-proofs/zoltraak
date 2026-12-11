module

public import RCSModel.XMSS.Bindings
public import RCSModel.Extraction.WordLowering
public import RCSModel.Extraction.BooleanRows

/-! Boolean affine descriptions commute with the verifier's field embedding. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

export RCSModel.Extraction.PermCS (embedF2 embedF2_eq frame_embed embedF2_nat evalBitForm evalBitForm_terms)

private theorem parity_linear (form : BitForm) (bit column : Nat) :
    (if form.terms.toList.count column % 2 = 1 then basis bit else 0) =
      basis bit * embedF2 (form.linear column) := by
  rw [BitForm.linear, embedF2_nat]
  split <;> simp_all

private theorem constant_linear (form : BitForm) (bit : Nat) :
    (if form.constant then basis bit else 0) = basis bit * embedF2 form.affineConstant := by
  simp only [BitForm.affineConstant]
  cases form.constant <;> simp

private theorem row_evaluation {wires : Nat} (form : BitForm) (bit : Nat) (frame : Frame wires) :
    (∑ column, (basis bit * embedF2 (form.linear column.val)) * frame.toField column) +
      basis bit * embedF2 form.affineConstant = basis bit * embedF2 (evalBitForm form frame) := by
  simp only [evalBitForm, map_add, map_sum, map_mul, mul_add, Finset.mul_sum,
    frame_embed, mul_assoc]

private theorem accumulated_forms {wires : Nat} (entries : List (BitForm × Nat))
    (frame : Frame wires) :
    (∑ column, (entries.map fun entry =>
        basis entry.2 * embedF2 (entry.1.linear column.val)).sum * frame.toField column) +
      (entries.map fun entry => basis entry.2 * embedF2 entry.1.affineConstant).sum =
      (entries.map fun entry => basis entry.2 * embedF2 (evalBitForm entry.1 frame)).sum := by
  induction entries with
  | nil => simp
  | cons entry entries ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    have current := row_evaluation entry.1 entry.2 frame
    rw [← current, ← ih]
    ring

/--
The actual affine port matrix evaluates each output bit over F2, then packs its
result in the polynomial basis. Duplicate bit terms are reduced modulo two.
This is an evaluation identity, not merely an F64-range statement.
-/
theorem affine_port_evaluation {wires : Nat} (bits : Array BitForm) (frame : Frame wires) :
    evalWord (.affine bits) frame.toField =
      (bits.toList.zipIdx.map fun entry =>
        basis entry.2 * embedF2 (evalBitForm entry.1 frame)).sum := by
  unfold evalWord
  simp only [PortWord.linear, PortWord.affineConstant]
  simp_rw [parity_linear, constant_linear]
  exact accumulated_forms bits.toList.zipIdx frame

end RCSModel.XMSS.Production
