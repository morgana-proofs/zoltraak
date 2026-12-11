module

public import RCSModel.Recursive.ComponentsSlices

/-! Logical slicing of authenticated machine words; shifts use natural division. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

/-- A smaller slice is obtained by shifting and truncating the enclosing word. -/
theorem sliceWord_subrange {wires : Nat} (frame : Frame wires)
    (start enclosing shift count : Nat) (fits : enclosing ≤ 64)
    (contained : shift+count ≤ enclosing) (bounded : start+enclosing ≤ wires) :
    (sliceWord frame (start+shift) count).toNat =
      (sliceWord frame start enclosing).toNat / 2^shift % 2^count := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases low : i < count
  · rw [sliceWord_testBit frame (start+shift) count (by omega) (by omega) ⟨i,low⟩]
    rw [Nat.testBit_div_two_pow]
    rw [sliceWord_testBit frame start enclosing fits bounded ⟨i+shift,by omega⟩]
    have index : (⟨start+shift+i,by omega⟩ : Fin wires) = ⟨start+(i+shift),by omega⟩ := Fin.ext (by change start+shift+i = start+(i+shift); omega)
    simp only [index,low,decide_true,Bool.true_and]
  · have bound := sliceWord_bound frame (start+shift) count (by omega)
    have high := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : count ≤ i)))
    simp [high,low]

theorem sliceWord_getLsbD {wires : Nat} (frame : Frame wires) (start count : Nat)
    (fits : count ≤ 64) (bounded : start+count ≤ wires) (i : Nat) :
    (sliceWord frame start count).toBitVec.getLsbD i =
      if h : i < count then decide (frame ⟨start+i,by omega⟩ ≠ 0) else false := by
  change (sliceWord frame start count).toNat.testBit i = _
  by_cases low : i < count
  · simp only [low,↓reduceDIte]
    exact sliceWord_testBit frame start count fits bounded ⟨i,low⟩
  · simp only [low,↓reduceDIte]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (sliceWord_bound frame start count fits)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : count ≤ i)))

theorem sliceWord_getElem {wires : Nat} (frame : Frame wires) (start count : Nat)
    (fits : count ≤ 64) (bounded : start+count ≤ wires) (i : Nat) (inside : i < 64) :
    (sliceWord frame start count).toBitVec[i] =
      if h : i < count then decide (frame ⟨start+i,by omega⟩ ≠ 0) else false := by
  rw [← BitVec.getLsbD_eq_getElem]
  exact sliceWord_getLsbD frame start count fits bounded i

/-- The word-level mask-and-shift operation is ordinary quotient and truncation. -/
theorem slice_toNat (word : BitVec 64) (start count : Nat) (fits : count ≤ 64) :
    (slice word start count).toNat = word.toNat / 2^start % 2^count := by
  have powers : 2^count ≤ 2^64 := Nat.pow_le_pow_right (by decide : 0 < 2) fits
  have positive := Nat.two_pow_pos count
  have maskBound : 2^count-1 < 2^64 := by omega
  simp only [slice,BitVec.toNat_and,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  change word.toNat / 2^start &&& ((2^count-1)%2^64) = _
  rw [Nat.mod_eq_of_lt maskBound,Nat.and_two_pow_sub_one_eq_mod]

/-- A narrow operand supplies zero to every higher addition bit. -/
theorem wordBitForm_sliceWord_extended {wires : Nat} (frame : Frame wires)
    (start count : Nat) (fits : count ≤ 64) (bounded : start+count ≤ wires) (i : Nat) :
    evalBitForm (wordBitForm start count i) frame =
      bitField ((sliceWord frame start count).toNat.testBit i) := by
  by_cases low : i < count
  · exact wordBitForm_sliceWord frame start count fits bounded i low
  · have high := Nat.testBit_lt_two_pow (lt_of_lt_of_le (sliceWord_bound frame start count fits)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : count ≤ i)))
    simp [wordBitForm,low,evalBitForm_zero,high,bitField]

end RCSModel.XMSS.Production
