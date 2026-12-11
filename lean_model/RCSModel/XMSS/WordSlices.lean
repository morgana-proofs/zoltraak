module

public import RCSModel.XMSS.WordPorts
public import RCSModel.XMSS.SliceOps
public import RCSModel.XMSS.Decoder

/-! Subword views of the complete machine-word interpretation of an arbitrary frame. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

theorem frameWord_getLsbD {words} (frame : Frame (64*words)) (source : Fin words)
    (bit : Nat) (inside : bit < 64) :
    (packedFrame (frameWord frame source)).toBitVec.getLsbD bit =
      decide (frame ⟨64*source.val+bit,by omega⟩ ≠ 0) := by
  exact packedBits_getLsb (fun i => decide (frameWord frame source i ≠ 0)) ⟨bit,inside⟩

theorem frameWord_getElem {words} (frame : Frame (64*words)) (source : Fin words)
    (bit : Nat) (inside : bit < 64) :
    (packedFrame (frameWord frame source)).toBitVec[bit] =
      decide (frame ⟨64*source.val+bit,by omega⟩ ≠ 0) :=
  frameWord_getLsbD frame source bit inside

theorem frameWord_slice {words} (frame : Frame (64*words)) (source : Fin words)
    (count : Nat) (fits : count ≤ 64) :
    (sliceWord frame (64*source.val) count).toNat =
      (packedFrame (frameWord frame source)).toNat % 2^count := by
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [Nat.testBit_mod_two_pow]
  by_cases low : bit < count
  · rw [sliceWord_testBit frame _ count fits (by omega) ⟨bit,low⟩]
    have full := packedBits_getLsb (fun i => decide (frameWord frame source i ≠ 0))
      ⟨bit,by omega⟩
    change (packedFrame (frameWord frame source)).toNat.testBit bit =
      decide (frame ⟨64*source.val+bit,by omega⟩ ≠ 0) at full
    simp only [low,decide_true,Bool.true_and]
    exact full.symm
  · have high := Nat.testBit_lt_two_pow (lt_of_lt_of_le (sliceWord_bound frame (64*source.val) count fits)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : count ≤ bit)))
    simp only [high,low,decide_false,Bool.false_and]

theorem frameWord_subslice {words} (frame : Frame (64*words)) (source : Fin words)
    (shift count : Nat) (fits : shift+count ≤ 64) :
    (sliceWord frame (64*source.val+shift) count).toNat =
      (packedFrame (frameWord frame source)).toNat / 2^shift % 2^count := by
  have sub := sliceWord_subrange frame (64*source.val) 64 shift count (by decide) fits (by omega)
  have full := frameWord_slice frame source 64 (by decide)
  have bound := (packedFrame (frameWord frame source)).toBitVec.isLt
  change (packedFrame (frameWord frame source)).toNat < 2^64 at bound
  rw [Nat.mod_eq_of_lt bound] at full
  rw [full] at sub
  exact sub

theorem frameWord_subslice_view {words} (frame : Frame (64*words)) (source : Fin words)
    (shift count : Nat) (fits : shift+count ≤ 64) :
    (sliceWord frame (64*source.val+shift) count).toBitVec =
      slice (packedFrame (frameWord frame source)).toBitVec shift count := by
  apply BitVec.eq_of_toNat_eq
  rw [slice_toNat _ shift count (by omega)]
  simpa only [UInt64.toNat_toBitVec] using frameWord_subslice frame source shift count fits

theorem decodedIndex_sliceWord {wires} (frame : Frame wires) (fits : 3 ≤ wires) :
    (decodedIndex (fun i => decide (frame ⟨i.val,by omega⟩ ≠ 0))).val =
      (sliceWord frame 0 3).toNat := by
  apply Nat.eq_of_testBit_eq
  intro bit
  by_cases low : bit < 3
  · rw [decodedIndex_bit _ ⟨bit,low⟩,
      sliceWord_testBit frame 0 3 (by decide) (by omega) ⟨bit,low⟩]
    simp only [Nat.zero_add]
  · have left := Nat.testBit_lt_two_pow (lt_of_lt_of_le (decodedIndex (fun i : Fin 3 => decide (frame ⟨i.val,by omega⟩ ≠ 0))).isLt
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ bit)))
    have right := Nat.testBit_lt_two_pow (lt_of_lt_of_le (sliceWord_bound frame 0 3 (by decide))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ bit)))
    rw [left,right]

end RCSModel.XMSS.Production
