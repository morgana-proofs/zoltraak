module

public import RCSModel.XMSS.NatFrames
public import RCSModel.Recursive.ComponentsSlices

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

/-- Slicing the low bits of a bounded honest word recovers its original natural value. -/
theorem natFrame_sliceWord {words : Nat} (values : Fin words → Nat) (source : Fin words)
    (width : Nat) (fits : width ≤ 64) (bound : values source < 2^width) :
    (sliceWord (natFrame values) (64*source.val) width).toNat = values source := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases low : i < width
  · have coordinate : 64*source.val+width ≤ 64*words := by omega
    rw [sliceWord_testBit _ _ _ fits coordinate ⟨i,low⟩]
    have bit := natFrame_bit values source ⟨i,by omega⟩
    rw [bit]
    have binary (flag : Bool) : decide (bitField flag ≠ 0) = flag := by cases flag <;> decide
    exact binary _
  · have leftBound := sliceWord_bound (natFrame values) (64*source.val) width fits
    have rightHigh := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : width ≤ i)))
    have leftHigh := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le leftBound (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : width ≤ i)))
    rw [leftHigh,rightHigh]

end RCSModel.XMSS.Production
