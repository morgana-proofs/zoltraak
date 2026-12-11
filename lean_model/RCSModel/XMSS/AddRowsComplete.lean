module

public import RCSModel.XMSS.AddRows

/-! Completeness of the sparse carry equations used by honest visit construction. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem addRows_complete {wires width a b s} (_positive : 0 < width)
    (af bf sf : Nat → BitForm) (frame : Frame wires)
    (ha : ∀ i < width, evalBitForm (af i) frame = bitField (a.testBit i))
    (hb : ∀ i < width, evalBitForm (bf i) frame = bitField (b.testBit i))
    (hs : ∀ i < width, evalBitForm (sf i) frame = bitField (s.testBit i))
    (_aBound : a < 2^width) (_bBound : b < 2^width) (sBound : s < 2^width) (sum : a+b=s) :
    ∀ row : Fin (width+1),
      let forms := addRow width af bf sf row
      evalBitForm (forms.getD 0 {}) frame * evalBitForm (forms.getD 1 {}) frame =
        evalBitForm (forms.getD 2 {}) frame := by
  have sumBound : a+b < 2^width := by rw [sum]; exact sBound
  have valid := Arithmetic.rows_of_sum sumBound
  rw [sum] at valid
  have carries := carryForm_eval af bf sf frame ha hb hs
  intro row
  by_cases base : row.val = 0
  · have shape : addRow width af bf sf row = #[{}, {}, carryForm width af bf sf 0] := by
      simp [addRow,base]
    rw [shape]
    change evalBitForm {} frame * evalBitForm {} frame = evalBitForm (carryForm width af bf sf 0) frame
    rw [evalBitForm_zero, zero_mul, carries, valid.1]
    rfl
  · have bound : row.val-1 < width := by have := row.isLt; omega
    have shape : addRow width af bf sf row =
        #[xorForm (af (row.val-1)) (carryForm width af bf sf (row.val-1)),
          xorForm (bf (row.val-1)) (carryForm width af bf sf (row.val-1)),
          xorForm (carryForm width af bf sf (row.val-1+1)) (carryForm width af bf sf (row.val-1))] := by
      simp [addRow,base]
    rw [shape]
    change evalBitForm (xorForm (af (row.val-1)) (carryForm width af bf sf (row.val-1))) frame *
      evalBitForm (xorForm (bf (row.val-1)) (carryForm width af bf sf (row.val-1))) frame =
      evalBitForm (xorForm (carryForm width af bf sf (row.val-1+1)) (carryForm width af bf sf (row.val-1))) frame
    simp only [evalBitForm_xor, carries, ha _ bound, hb _ bound, ← bitField_xor]
    exact (bit_product_iff _ _ _).mpr (valid.2 (row.val-1) bound)

/-- Coefficient equality transfers raw row equations in both directions. -/
theorem sameRow_equation_iff {wires} (actual expected : Array BitForm)
    (valid : sameRow actual expected = true) (frame : Frame wires) :
    (evalBitForm (actual.getD 0 {}) frame * evalBitForm (actual.getD 1 {}) frame =
      evalBitForm (actual.getD 2 {}) frame) ↔
    (evalBitForm (expected.getD 0 {}) frame * evalBitForm (expected.getD 1 {}) frame =
      evalBitForm (expected.getD 2 {}) frame) := by
  have sides : ∀ side ∈ #[0,1,2],
      sameForm (actual.getD side {}) (expected.getD side {}) = true := by
    simpa only [sameRow, Array.all_eq_true'] using valid
  rw [sameForm_eval _ _ (sides 0 (by simp)) frame,
    sameForm_eval _ _ (sides 1 (by simp)) frame,
    sameForm_eval _ _ (sides 2 (by simp)) frame]

end RCSModel.XMSS.Production
