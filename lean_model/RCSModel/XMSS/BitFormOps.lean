module

public import RCSModel.XMSS.AffineBits
public import RCSModel.XMSS.Production
public import RCSModel.Recursive.ComponentsAffine

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem evalBitForm_single {wires} (frame : Frame wires) (column : Nat)
    (bound : column < wires) (constant : Bool) :
    evalBitForm ⟨constant,#[column]⟩ frame = frame ⟨column,bound⟩ + if constant then 1 else 0 :=
  singleton_eval ⟨column,bound⟩ frame constant

theorem evalBitForm_pair {wires} (frame : Frame wires) (left right : Nat)
    (leftBound : left < wires) (rightBound : right < wires) (constant : Bool) :
    evalBitForm ⟨constant,#[left,right]⟩ frame =
      frame ⟨left,leftBound⟩ + frame ⟨right,rightBound⟩ + if constant then 1 else 0 := by
  simpa using evalBitForm_terms [⟨left,leftBound⟩,⟨right,rightBound⟩] frame constant

theorem evalBitForm_constant {wires} (frame : Frame wires) (constant : Bool) :
    evalBitForm ⟨constant,#[]⟩ frame = if constant then 1 else 0 := by
  simp [evalBitForm,BitForm.linear,BitForm.affineConstant]

theorem nonzero_add (a b : ZMod 2) : decide (a+b ≠ 0) = (decide (a ≠ 0) ^^ decide (b ≠ 0)) := by
  revert a b
  decide

theorem zero_add (a b : ZMod 2) : decide (a+b = 0) = !(decide (a ≠ 0) ^^ decide (b ≠ 0)) := by
  revert a b
  decide

theorem nonzero_add_one (a : ZMod 2) : decide (a+1 ≠ 0) = !decide (a ≠ 0) := by
  revert a
  decide

theorem affineWord_bound {wires} (bits : Array BitForm) (frame : Frame wires) (fits : bits.size ≤ 64) :
    (RCSModel.Recursive.Components.affineWord bits frame).toNat < 2^bits.size := by
  apply packedFrame_bound _ fits
  intro i high
  simp [RCSModel.Recursive.Components.affineFrame,show ¬i.val < bits.size by omega]

theorem affineWord_getLsbD {wires} (bits : Array BitForm) (frame : Frame wires)
    (fits : bits.size ≤ 64) (i : Fin 64) :
    (RCSModel.Recursive.Components.affineWord bits frame).toBitVec.getLsbD i.val =
      if h : i.val < bits.size then decide (evalBitForm bits[i.val] frame ≠ 0) else false := by
  by_cases low : i.val < bits.size
  · simp only [low,↓reduceDIte]
    exact RCSModel.Recursive.Components.affineWord_getLsb bits frame i low
  · simp only [low,↓reduceDIte]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (affineWord_bound bits frame fits)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : bits.size ≤ i.val)))

theorem affineWord_getElem {wires} (bits : Array BitForm) (frame : Frame wires)
    (fits : bits.size ≤ 64) (i : Nat) (inside : i < 64) :
    (RCSModel.Recursive.Components.affineWord bits frame).toBitVec[i] =
      if h : i < bits.size then decide (evalBitForm bits[i] frame ≠ 0) else false :=
  affineWord_getLsbD bits frame fits ⟨i,inside⟩

theorem bitField_nonzero_eq (value : Bool) : decide (bitField value ≠ 0) = value := by
  cases value <;> decide

end RCSModel.XMSS.Production
