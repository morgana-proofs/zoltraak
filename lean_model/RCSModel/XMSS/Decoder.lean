module

public import RCSModel.XMSS.BooleanRows
public import Mathlib.Tactic.FinCases

/-! The eight-way Boolean decoder used by the production WOTS block. -/

@[expose] public section
namespace RCSModel.XMSS.Production

def decodedIndex (input : Fin 3 → Bool) : Fin 8 :=
  ⟨(if input 0 then 1 else 0)+(if input 1 then 2 else 0)+(if input 2 then 4 else 0),by
    split_ifs <;> omega⟩

theorem decodedIndex_bit (input : Fin 3 → Bool) (i : Fin 3) :
    (decodedIndex input).val.testBit i.val = input i := by
  fin_cases i <;>
    cases a : input 0 <;> cases b : input 1 <;> cases c : input 2 <;>
    simp [decodedIndex,a,b,c] <;> decide

private theorem matching_bit (a b : Bool) : bitField a+bitField b=0 ↔ a=b := by
  cases a <;> cases b <;> decide

/-- The selector equations plus parity force precisely one active selector,
namely the index encoded by the three authenticated input bits. -/
theorem decoder_sound (input : Fin 3 → Bool) (selectors : Fin 8 → ZMod 2)
    (gates : ∀ index : Fin 8, ∀ bit : Fin 3,
      selectors index * (bitField (input bit)+bitField (index.val.testBit bit.val)) = 0)
    (parity : ∑ index, selectors index = 1) :
    ∀ index, selectors index = if index = decodedIndex input then 1 else 0 := by
  have exclusive (index : Fin 8) (nonzero : selectors index ≠ 0) : index = decodedIndex input := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro bit
    by_cases low : bit < 3
    · have row := gates index ⟨bit,low⟩
      have bits := matching_bit (input ⟨bit,low⟩) (index.val.testBit bit) |>.mp
        ((mul_eq_zero.mp row).resolve_left nonzero)
      rw [decodedIndex_bit input ⟨bit,low⟩]
      exact bits.symm
    · have left := Nat.testBit_lt_two_pow (lt_of_lt_of_le index.isLt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ bit)))
      have right := Nat.testBit_lt_two_pow (lt_of_lt_of_le (decodedIndex input).isLt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ bit)))
      rw [left,right]
  have other (index : Fin 8) (different : index ≠ decodedIndex input) : selectors index = 0 := by
    by_contra nonzero
    exact different (exclusive index nonzero)
  have active : selectors (decodedIndex input) = 1 := by
    rw [Finset.sum_eq_single (decodedIndex input)] at parity
    · exact parity
    · intro index _ different
      exact other index different
    · simp
  intro index
  by_cases equal : index = decodedIndex input
  · simpa only [equal,↓reduceIte] using active
  · simp only [equal,↓reduceIte]
    exact other index equal

end RCSModel.XMSS.Production
