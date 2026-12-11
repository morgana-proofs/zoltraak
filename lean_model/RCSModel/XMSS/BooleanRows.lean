module

public import RCSModel.XMSS.Gates
public import RCSModel.R1CSKeccakPermCS

/-! Interpret the Boolean matrix rows as the bit gates used by the word-level proofs. -/

@[expose] public section

namespace RCSModel.XMSS

def bitField (value : Bool) : ZMod 2 := if value then 1 else 0

theorem bitField_inj (a b : Bool) : bitField a = bitField b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem bitField_and (a b : Bool) :
    bitField (a && b) = bitField a * bitField b := by
  cases a <;> cases b <;> decide

theorem bitField_xor (a b : Bool) :
    bitField (a ^^ b) = bitField a + bitField b := by
  cases a <;> cases b <;> decide

theorem bit_product_iff (a b c : Bool) :
    bitField a * bitField b = bitField c ↔ (a && b) = c := by
  rw [← bitField_and, bitField_inj]

/-- A satisfied concrete matrix row establishes its interpreted Boolean product. -/
theorem concrete_row_sound {rows wires : Nat}
    (matrices : R1CSKeccakPermCS.R1csMatrices (ZMod 2) rows wires)
    (frame : Fin wires → ZMod 2) (holds : matrices.Holds frame)
    (row : Fin rows) (a b c : Bool)
    (ha : matrices.A.eval frame row = bitField a)
    (hb : matrices.B.eval frame row = bitField b)
    (hc : matrices.C.eval frame row = bitField c) : (a && b) = c := by
  have equation := congrFun holds row
  change matrices.A.eval frame row * matrices.B.eval frame row = matrices.C.eval frame row at equation
  rw [ha, hb, hc] at equation
  exact (bit_product_iff a b c).mp equation

def ProductFieldRows (flag : Bool) (value mask : BitVec 64) : Prop :=
  ∀ i, i < 64 → bitField flag * bitField (value.getLsbD i) = bitField (mask.getLsbD i)

theorem productFieldRows_iff {flag : Bool} {value mask : BitVec 64} :
    ProductFieldRows flag value mask ↔ MaskRows flag value mask := by
  constructor
  · intro rows i bound
    exact ((bit_product_iff _ _ _).mp (rows i bound)).symm
  · intro rows i bound
    exact (bit_product_iff _ _ _).mpr (rows i bound).symm

/-- The row equations emitted for a word mask enforce the selected word exactly. -/
theorem select_field_rows {flag : Bool} {yes no mask output : BitVec 64}
    (rows : ProductFieldRows flag (yes ^^^ no) mask) (result : output = no ^^^ mask) :
    output = if flag then yes else no :=
  select_rows (productFieldRows_iff.mp rows) result

end RCSModel.XMSS
