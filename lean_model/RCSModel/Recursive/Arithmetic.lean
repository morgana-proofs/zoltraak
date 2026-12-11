module

public import Mathlib.Data.Nat.Bitwise

/-! The packed carry equations emitted by the component DSL's `assert_add`. -/

@[expose] public section
namespace RCSModel.Arithmetic

/-- Carry-in is recovered from the two operands and the claimed result.
The carry leaving the most significant bit is constrained to zero. -/
def carry (width a b s i : Nat) : Bool :=
  i < width && (a.testBit i ^^ b.testBit i ^^ s.testBit i)

def AddRows (width a b s : Nat) : Prop :=
  carry width a b s 0 = false ∧ ∀ i < width,
    let c := carry width a b s i
    ((a.testBit i ^^ c) && (b.testBit i ^^ c)) = (carry width a b s (i+1) ^^ c)

private theorem fullAdder (a b s c d : Bool) (bit : c = (a ^^ b ^^ s)) :
    (((a ^^ c) && (b ^^ c)) = (d ^^ c)) ↔ a.toNat+b.toNat+c.toNat = s.toNat+2*d.toNat := by
  revert bit
  decide +revert

private theorem decompose (n i : Nat) :
    n / 2^i = (n.testBit i).toNat + 2*(n / 2^(i+1)) := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_add_div (n/2^i) 2
  have bound := Nat.mod_lt (n/2^i) (by decide : 0 < 2)
  by_cases bit : n/2^i%2 = 1 <;> simp [bit] <;> omega

/-- Every satisfying frame enforces ordinary natural addition, including no overflow. -/
theorem sum_of_rows {width a b s : Nat} (ha : a < 2^width) (hb : b < 2^width)
    (hs : s < 2^width) (rows : AddRows width a b s) : a+b=s := by
  let c := carry width a b s
  have suffix : ∀ i ≤ width, a / 2^i + b / 2^i + (c i).toNat = s / 2^i := by
    intro i hi
    induction gap : width-i generalizing i with
    | zero =>
      have : i = width := by omega
      subst i
      simp [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hs, c, carry]
    | succ d ih =>
      have lt : i < width := by omega
      have rest := ih (i+1) (by omega) (by omega)
      have bits := (fullAdder (a.testBit i) (b.testBit i) (s.testBit i)
        (c i) (c (i+1)) (by simp [c,carry,lt])).mp (rows.2 i lt)
      have aStep := decompose a i
      have bStep := decompose b i
      have sStep := decompose s i
      omega
  simpa [c, rows.1] using suffix 0 (Nat.zero_le _)

private theorem carry_quotient {w a b : Nat} (fits : a+b < 2^w) (i : Nat) (hi : i ≤ w) :
    a/2^i + b/2^i + (carry w a b (a+b) i).toNat = (a+b)/2^i := by
  rcases lt_or_eq_of_le hi with lt | rfl
  · have step := Nat.add_div (a := a) (b := b) (Nat.two_pow_pos i)
    simp only [carry, decide_eq_true lt, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    split at step <;>
      by_cases x : a / 2^i % 2 = 1 <;> by_cases y : b / 2^i % 2 = 1 <;>
      by_cases z : (a+b) / 2^i % 2 = 1 <;> simp [*,Bool.xor] <;> omega
  · have ha : a < 2^i := by omega
    have hb : b < 2^i := by omega
    simp [carry, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt fits]

/-- A fitting sum satisfies the same Boolean rows using only the three public word
values. No existentially chosen carry column is needed. -/
theorem rows_of_sum {width a b : Nat} (fits : a+b < 2^width) : AddRows width a b (a+b) := by
  constructor
  · have h := carry_quotient fits 0 (Nat.zero_le _)
    cases he : carry width a b (a+b) 0 <;> simp_all
  · intro i hi
    apply (fullAdder (a.testBit i) (b.testBit i) ((a+b).testBit i) _ _
      (by simp [carry,hi])).mpr
    have h := carry_quotient fits i (Nat.le_of_lt hi)
    have next := carry_quotient fits (i+1) hi
    have da := decompose a i
    have db := decompose b i
    have ds := decompose (a+b) i
    omega

theorem rows_iff_add {width a b s : Nat} (ha : a < 2^width) (hb : b < 2^width)
    (hs : s < 2^width) : AddRows width a b s ↔ a+b = s :=
  ⟨sum_of_rows ha hb hs, by rintro rfl; exact rows_of_sum hs⟩

end RCSModel.Arithmetic
