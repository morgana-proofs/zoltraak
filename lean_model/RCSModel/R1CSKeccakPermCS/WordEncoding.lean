module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Algebra
public import Statement.Field

/-!
# Word encoding

A frame is addressed in bits. Port rows and native constraints compare values
in the same two fields as the standalone verifier. A 64-bit word encodes the
coefficients of the binary polynomial in little-endian order.
-/

@[expose] public section

namespace RCSModel.R1CSKeccakPermCS

abbrev F64 := LeanVM.Parameters.K
abbrev F128 := LeanVM.Parameters.E

/-- Boolean constraints embedded into the verifier extension retain characteristic two. -/
instance instCharPF128 : CharP F128 2 :=
  charP_of_injective_algebraMap' (R := F64) (A := F128) 2

abbrev word_to_F64 := LeanVM.Parameters.K.ofLane
abbrev F64_to_F128 := LeanVM.Parameters.ofK

def word_to_F128 (w : UInt64) : F128 := F64_to_F128 (word_to_F64 w)

/-- Each position in a padded port message holds one 64-bit field word. -/
abbrev Message (bus_words : ℕ) := Fin bus_words → UInt64
/-- Each position in a component's witness holds one binary field element. -/
abbrev Frame (n_bits : ℕ) := Fin n_bits → ZMod 2

/-- Embed each Boolean column as zero or one in the verifier field. -/
def Frame.toField {n_bits : ℕ} (w : Frame n_bits) : Fin n_bits → F128 :=
  fun i ↦ if w i = 0 then 0 else 1

/-- Comparing encoded port entries distinguishes all 64-bit words. -/
theorem word_to_F128_injective : Function.Injective word_to_F128 := by
  intro a b h
  have hw : word_to_F64 a = word_to_F64 b := (algebraMap F64 F128).injective h
  exact congrArg LeanVM.Parameters.K.lane hw

end RCSModel.R1CSKeccakPermCS
