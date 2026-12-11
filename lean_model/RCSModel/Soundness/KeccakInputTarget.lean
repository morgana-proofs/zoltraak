module

public import RCSModel.Soundness.KeccakInputPairing

/-! Short packs at the final opening. If fewer than four instance variables
exist, RMFE still has sixteen coefficients. The extra coefficients multiply
zero states, so dropping those lanes preserves the claimed sum. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakInput

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Standalone RCSModel.Accumulator TensorSemantics Finset

private theorem reindex (m count : Nat) (high mu : List E) (f : Nat → E)
    (zeros : ∀ i, count ≤ i → f i = 0) (bound : m ≤ 4)
    (small : m = 4 ∨ high.length = 0 ∧ count ≤ 2^m) :
    (∑ g ∈ range (2^high.length), eqIndex high g *
      ∑ i ∈ range 16, mu.getD i 0 * f (i+16*g)) =
    ∑ y ∈ range (2^(m+high.length)), eqIndex high (y/2^m) * (mu.getD (y%2^m) 0 * f y) := by
  have lanes : 2^m ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) bound
  rw [pow_add,mul_comm (2^m) _,Finset.sum_range_mul]
  apply sum_congr rfl
  intro g hg
  have scale : 16*g = 2^m*g := by
    rcases small with full | ⟨empty,_⟩
    · simp [full]
    · have := mem_range.mp hg
      simp only [empty,pow_zero,Nat.lt_one_iff] at this
      simp [this]
  let term := fun i ↦ mu.getD i 0 * f (i+16*g)
  have cut : ∑ i ∈ range (2^m),term i = ∑ i ∈ range 16,term i :=
    Finset.sum_subset (Finset.range_mono lanes) fun i hi outside ↦ by
      have il := mem_range.mpr.mt outside
      rcases small with full | ⟨_,fits⟩
      · subst m; exact (il (by simpa using hi)).elim
      · simp only [term,zeros (i+16*g) (by omega),mul_zero]
  change eqIndex high g * (∑ i ∈ range 16,term i) = _
  rw [← cut,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have il : i < 2^m := mem_range.mp hi
  rw [Nat.add_comm (2^m*g) i,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt il,zero_add]
  simp [term,scale,Nat.add_mod,Nat.mod_eq_of_lt il]

theorem pairing_eq_value (m count : Nat) (mu weights high : List E) (h : E) (st : States)
    (zeros : KeccakStates.ZeroPadding st count) (bound : m ≤ 4)
    (small : m = 4 ∨ high.length = 0 ∧ count ≤ 2^m) :
    pairing m mu weights high h st = KeccakStates.value st high h mu weights := by
  let f := fun t y ↦ ∑ j ∈ range 1600, weights.getD j 0 * bitE (st t y j)
  have empty (t y : Nat) (out : count ≤ y) : f t y = 0 := by simp [f,zeros t y out,bitE]
  let summation := fun t ↦ ∑ y ∈ range (2^(m+high.length)),
    eqIndex high (y/2^m) * (mu.getD (y%2^m) 0 * f t y)
  have groups (t : Nat) : (∑ g ∈ range (2^high.length),
      eqAt high g * ∑ i ∈ range 16,mu.getD i 0*f t (i+16*g)) = summation t := by
    simpa only [eqIndex_eq_eqAt,summation] using reindex m count high mu (f t) (empty t) bound small
  have rhs : KeccakStates.value st high h mu weights = (1+h)*summation 0+h*summation 1 := by
    unfold KeccakStates.value
    change (∑ t ∈ range 2,eqAt [h] t * ∑ g ∈ range (2^high.length),
      eqAt high g * ∑ i ∈ range 16,mu.getD i 0*f t (i+16*g)) = _
    simp_rw [groups]
    simp [Finset.sum_range_succ,eqAt_cons]
  rw [rhs]
  unfold pairing summation
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro y _
  simp only [f,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold mixed
  ring

theorem sum_eq_claimSum (m count : Nat) (mu weights high : List E) (h : E) (st : States)
    (zeros : KeccakStates.ZeroPadding st count) (bound : m ≤ 4)
    (small : m = 4 ∨ high.length = 0 ∧ count ≤ 2^m) :
    Cube.sum (m+11) (summand m mu weights high h st) =
      claimSum st high.length (high++[h]) mu weights := by
  rw [sum_eq_pairing,pairing_eq_value m count mu weights high h st zeros bound small,
    KeccakStates.value_eq_claimSum]

end RCSModel.Soundness.KeccakInput
end
