module

public import RCSModel.XMSS.Control

/-! Word-level consequences of the Boolean gate rows used by XMSS dispatch. -/

@[expose] public section

namespace RCSModel.XMSS

/-- One Boolean product row for each lane of the word mask. -/
def MaskRows (flag : Bool) (value mask : BitVec 64) : Prop :=
  ∀ i, i < 64 → mask.getLsbD i = (flag && value.getLsbD i)

theorem maskRows_value {flag : Bool} {value mask : BitVec 64}
    (rows : MaskRows flag value mask) : mask = if flag then value else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [rows i bound]
  cases flag <;> simp

/-- These are the rows emitted by `gated_eq` for the XOR of its two words. -/
def GatedEqualityRows (flag : Bool) (a b : BitVec 64) : Prop :=
  ∀ i, i < 64 → (flag && (a ^^^ b).getLsbD i) = false

private theorem xor_false_iff (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem gatedEquality_active {a b : BitVec 64}
    (rows : GatedEqualityRows true a b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have row := rows i bound
  simp only [Bool.true_and, BitVec.getLsbD_xor] at row
  exact (xor_false_iff _ _).mp row

theorem gatedEquality_inactive (a b : BitVec 64) :
    GatedEqualityRows false a b := by
  intro i bound
  rfl

/-- Mask-product constraints suffice to implement the selected target word. -/
theorem select_rows {flag : Bool} {yes no mask output : BitVec 64}
    (rows : MaskRows flag (yes ^^^ no) mask) (result : output = no ^^^ mask) :
    output = if flag then yes else no := by
  rw [result, maskRows_value rows]
  cases flag
  · simp
  · change no ^^^ (yes ^^^ no) = yes
    rw [BitVec.xor_comm yes no, ← BitVec.xor_assoc]
    simp

/-- Every checksum prefix fits in the circuit's eight-bit running-sum words. -/
theorem checksum_prefix_fits (digits : List (Fin 4)) (bound : digits.length ≤ 64) :
    digitSum digits < 256 := by
  have total := digitSum_add_chainHashes digits
  omega

end RCSModel.XMSS
