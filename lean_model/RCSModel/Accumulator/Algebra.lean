module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Algebraic obligations of the accumulator

These statements are deterministic. They identify the algebraic bad events that
an interactive/ROM security proof must bound, without assuming that concrete
sponge outputs are independent random field elements.
-/

@[expose] public section
namespace RCSModel.Accumulator.Algebra

open scoped BigOperators

variable {F X I : Type*} [Field F] [Fintype X] [Fintype I]

structure Claim (F X : Type*) where
  weight : X → F
  value : F

/-- The exact linear functional that an incoming claim asserts. -/
def actual (table : X → F) (claim : Claim F X) : F :=
  ∑ x, claim.weight x * table x

def Valid (table : X → F) (claim : Claim F X) : Prop := actual table claim = claim.value

def batchTarget (claims : I → Claim F X) (weights : I → F) : F :=
  ∑ i, weights i * (claims i).value

def batchWeight (claims : I → Claim F X) (weights : I → F) (x : X) : F :=
  ∑ i, weights i * (claims i).weight x

/-- Linear combination commutes with evaluation of a linear functional. -/
theorem actual_batch (table : X → F) (claims : I → Claim F X) (weights : I → F) :
    (∑ x, batchWeight claims weights x * table x) =
      ∑ i, weights i * actual table (claims i) := by
  simp only [batchWeight, Finset.sum_mul, actual, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Every collection of valid claims gives the honest sumcheck target. -/
theorem batch_complete (table : X → F) (claims : I → Claim F X) (weights : I → F)
    (valid : ∀ i, Valid table (claims i)) :
    (∑ x, batchWeight claims weights x * table x) = batchTarget claims weights := by
  rw [actual_batch]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (weights i * ·) (valid i)

/-- An invalid batched target has exactly the independently weighted input errors. -/
theorem batch_error (table : X → F) (claims : I → Claim F X) (weights : I → F) :
    batchTarget claims weights - (∑ x, batchWeight claims weights x * table x) =
      ∑ i, weights i * ((claims i).value - actual table (claims i)) := by
  rw [actual_batch]
  simp only [batchTarget, mul_sub, Finset.sum_sub_distrib]

/-- Holding every other combiner fixed, a nonzero input error admits at most one
value for this combiner that makes the entire weighted error vanish. -/
theorem unique_cancelling_weight {error rest a b : F} (nonzero : error ≠ 0)
    (ha : a * error + rest = 0) (hb : b * error + rest = 0) : a = b := by
  exact (mul_right_cancel₀ nonzero) (add_right_cancel (ha.trans hb.symm))

/-- Two distinct round polynomials are forced by different cube-sum claims. -/
theorem round_polynomials_ne {claimed honest : Polynomial F}
    (wrong : claimed.eval 0 + claimed.eval 1 ≠ honest.eval 0 + honest.eval 1) :
    claimed ≠ honest := by
  intro h
  exact wrong (by rw [h])

/-- The sumcheck round's exceptional challenges are roots of a nonzero
polynomial whose degree is bounded by the round degree. -/
theorem round_bad_card_le [Fintype F] [DecidableEq F]
    (claimed honest : Polynomial F) (distinct : claimed ≠ honest) {degree : Nat}
    (claimedDegree : claimed.natDegree ≤ degree) (honestDegree : honest.natDegree ≤ degree) :
    (Finset.univ.filter fun challenge ↦ claimed.eval challenge = honest.eval challenge).card ≤ degree := by
  have nonzero : claimed - honest ≠ 0 := sub_ne_zero.mpr distinct
  have roots : (Finset.univ.filter fun challenge ↦ claimed.eval challenge = honest.eval challenge).val ⊆
      (claimed - honest).roots := by
    intro challenge mem
    have equal : claimed.eval challenge = honest.eval challenge := (Finset.mem_filter.mp mem).2
    exact (Polynomial.mem_roots nonzero).mpr (by simpa [Polynomial.IsRoot, Polynomial.eval_sub] using sub_eq_zero.mpr equal)
  exact (Polynomial.card_le_degree_of_subset_roots roots).trans
    ((Polynomial.natDegree_sub_le claimed honest).trans (max_le claimedDegree honestDegree))

end RCSModel.Accumulator.Algebra
end
