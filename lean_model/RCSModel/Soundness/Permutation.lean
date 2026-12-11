module

public import RCSModel.Standalone.Bus
public import RCSModel.R1CSKeccakPermCS.WordEncoding
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Roots
public import VCVio.OracleComp.Constructions.SampleableType.SchwartzZippel

/-! Binding of the independent word challenges and the shifted product used by the bus.
The field experiment in the final theorem samples one point after fixing both multisets. -/

@[expose] public section

namespace RCSModel.Soundness.Bus

open MvPolynomial
open scoped BigOperators ENNReal
open OracleComp

variable {F : Type} [Field F] {w : Nat}

noncomputable def tuplePolynomial (m : Fin w → F) : MvPolynomial (Fin w) F :=
  ∑ i, C (m i) * X i

theorem tuplePolynomial_injective : Function.Injective (tuplePolynomial (F := F) (w := w)) := by
  intro s t h
  funext i
  have e := congrArg (MvPolynomial.eval (fun j ↦ if i = j then (1 : F) else 0)) h
  simpa [tuplePolynomial] using e

/-- Coordinate zero is the independent shift. Each remaining coordinate weights one padded word. -/
noncomputable def factor (m : Fin w → F) : MvPolynomial (Fin (w+1)) F :=
  X 0 + ∑ i, C (m i) * X i.succ

noncomputable def product (m : Multiset (Fin w → F)) : MvPolynomial (Fin (w+1)) F :=
  (m.map factor).prod

theorem split_factor (m : Fin w → F) :
    finSuccEquiv F w (factor m) = Polynomial.X - Polynomial.C (-tuplePolynomial m) := by
  simp only [factor, map_add, finSuccEquiv_X_zero, map_sum, map_mul, finSuccEquiv_X_succ,
    map_neg, sub_neg_eq_add, tuplePolynomial]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact (finSuccEquiv F w).commutes (m i)

theorem product_injective : Function.Injective (product (F := F) (w := w)) := by
  classical
  let root := fun m : Fin w → F ↦ -tuplePolynomial m
  have inj : Function.Injective root := fun _ _ h ↦ tuplePolynomial_injective (neg_inj.mp h)
  have recovers (m : Multiset (Fin w → F)) :
      (finSuccEquiv F w (product m)).roots = m.map root := by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (m.map root)]
    congr 1
    induction m using Multiset.induction_on with
    | empty => simp [product]
    | cons a m ih =>
      simp only [product, Multiset.map_cons, Multiset.prod_cons, map_mul, split_factor] at ih ⊢
      rw [ih]
  intro s t h
  apply Multiset.map_injective inj
  rw [← recovers, ← recovers, h]

theorem factor_degree (m : Fin w → F) : (factor m).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · induction (Finset.univ : Finset (Fin w)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply (totalDegree_add _ _).trans
      exact max_le ((totalDegree_mul _ _).trans (by simp)) ih

theorem product_degree (m : Multiset (Fin w → F)) : (product m).totalDegree ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp [product]
  | cons a m ih =>
    simpa [product, Nat.add_comm] using
      ((totalDegree_mul (factor a) (product m)).trans (Nat.add_le_add (factor_degree a) ih))

@[simp] theorem eval_factor (m : Fin w → F) (r : Fin (w+1) → F) :
    eval r (factor m) = r 0 + ∑ i, m i * r i.succ := by simp [factor]

@[simp] theorem eval_product (m : Multiset (Fin w → F)) (r : Fin (w+1) → F) :
    eval r (product m) = (m.map (fun t ↦ r 0 + ∑ i, t i * r i.succ)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [product]
  | cons a m ih => simpa [product] using congrArg (eval r (factor a) * ·) ih

/-- A disagreement of bus multisets gives a nonzero polynomial even with repeated messages,
different cardinalities, and all-zero payloads. The degree bound is exactly the larger count. -/
theorem mismatch {s t : Multiset (Fin w → F)} (h : s ≠ t) :
    product s - product t ≠ 0 ∧ (product s - product t).totalDegree ≤ max s.card t.card :=
  ⟨sub_ne_zero.mpr (fun e ↦ h (product_injective e)),
   (totalDegree_sub _ _).trans (max_le_max (product_degree s) (product_degree t))⟩

/-- Failure probability for two fixed, unequal multisets in the public-coin bus challenge. -/
theorem mismatch_probability [Fintype F] [DecidableEq F] [SampleableType (Fin (w+1) → F)]
    {s t : Multiset (Fin w → F)} (h : s ≠ t) :
    Pr{let r ← $ᵗ (Fin (w+1) → F)}[
      (s.map (fun m ↦ r 0 + ∑ i, m i * r i.succ)).prod =
      (t.map (fun m ↦ r 0 + ∑ i, m i * r i.succ)).prod] ≤
      ((max s.card t.card : Nat) : ℝ≥0∞) / Fintype.card F := by
  obtain ⟨hne,hdeg⟩ := mismatch h
  simpa only [map_sub, eval_product, sub_eq_zero] using
    (prEvent_eval_eq_zero_univ_le_div (product s-product t) hne hdeg)

/-- Word-valued port entries embed the abstract bus faithfully. This is the domain
condition needed when a verifier key describes ports using extension-field coefficients. -/
def encode (m : R1CSKeccakPermCS.Message w) : Fin w → LeanVM.Parameters.E :=
  R1CSKeccakPermCS.word_to_F128 ∘ m

theorem encode_injective : Function.Injective (encode (w := w)) := by
  intro a b h
  funext i
  exact R1CSKeccakPermCS.word_to_F128_injective (congrFun h i)

theorem word_balance_iff (s t : Multiset (R1CSKeccakPermCS.Message w)) :
    product (s.map encode) = product (t.map encode) ↔ s = t :=
  (product_injective.comp (Multiset.map_injective encode_injective)).eq_iff

/-- The field comparison in the bus requires the word-valuedness invariant separately.
The second tower generator is an example of an extension-field value with no word encoding. -/
theorem high_limb_is_not_word (w : UInt64) :
    LeanVM.Parameters.E.ofLimbs 0 1 ≠ R1CSKeccakPermCS.word_to_F128 w := by
  intro h
  have high := congrArg (fun v : LeanVM.Parameters.E ↦ v.limb 1) h
  have impossible : (1 : LeanVM.Parameters.K) = 0 := by
    calc
      _ = (LeanVM.Parameters.E.ofLimbs 0 1).limb 1 := rfl
      _ = _ := high
      _ = 0 := rfl
  exact one_ne_zero impossible

end RCSModel.Soundness.Bus
