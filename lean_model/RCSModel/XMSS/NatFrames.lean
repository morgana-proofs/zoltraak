module

public import RCSModel.XMSS.LoopAdditions

/-! Honest Boolean frames built from ordinary bounded word values. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def natFrame {words : Nat} (values : Fin words → Nat) : Frame (64*words) :=
  fun column => bitField ((values ⟨column.val/64, by have := column.isLt; omega⟩).testBit (column.val%64))

theorem natFrame_bit {words : Nat} (values : Fin words → Nat) (source : Fin words) (bit : Fin 64) :
    natFrame values ⟨64*source.val+bit.val, by omega⟩ = bitField ((values source).testBit bit.val) := by
  have divide : (64*source.val+bit.val)/64 = source.val := by omega
  have modulus : (64*source.val+bit.val)%64 = bit.val := by omega
  simp only [natFrame,divide,modulus]

theorem natFrame_wordBitForm {words : Nat} (values : Fin words → Nat) (source : Fin words)
    (width : Nat) (fits : width ≤ 64) (i : Nat) (inside : i < width) :
    evalBitForm (wordBitForm (64*source.val) width i) (natFrame values) =
      bitField ((values source).testBit i) := by
  have bitBound : i < 64 := by omega
  have equation := singleton_eval (⟨64*source.val+i, by omega⟩ : Fin (64*words)) (natFrame values) false
  change evalBitForm ⟨false,#[64*source.val+i]⟩ (natFrame values) =
    natFrame values ⟨64*source.val+i,by omega⟩ + 0 at equation
  rw [natFrame_bit values source ⟨i,bitBound⟩,add_zero] at equation
  simpa only [wordBitForm,inside,↓reduceIte] using equation

theorem natFrame_high_bit {words : Nat} (values : Fin words → Nat) (source : Fin words)
    (width : Nat) (bound : values source < 2^width) (bit : Fin 64) (high : width ≤ bit.val) :
    natFrame values ⟨64*source.val+bit.val,by omega⟩ = 0 := by
  rw [natFrame_bit]
  have zero := Nat.testBit_lt_two_pow (lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0 < 2) high))
  rw [zero]
  rfl

end RCSModel.XMSS.Production
