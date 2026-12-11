module

public import RCSModel.Soundness.Permutation
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Detection of a false row in a committed Boolean-cube table. This is the outer
random-point test used for native and Boolean gate residuals before the sumcheck reductions. -/

@[expose] public section

namespace RCSModel.Soundness.Zerocheck

open MvPolynomial OracleComp
open scoped BigOperators ENNReal

variable {F : Type} [Field F] {n : Nat}

abbrev Index (n : Nat) := Fin n → Bool

noncomputable def basisPolynomial (p : Index n) : MvPolynomial (Fin n) F :=
  ∏ i, if p i then X i else 1 - X i

noncomputable def extension (table : Index n → F) : MvPolynomial (Fin n) F :=
  ∑ p, C (table p) * basisPolynomial p

def vertex (p : Index n) (i : Fin n) : F := if p i then 1 else 0

theorem basis_at_vertex (p q : Index n) :
    eval (vertex (F := F) q) (basisPolynomial p) = if q = p then 1 else 0 := by
  classical
  rw [basisPolynomial, map_prod]
  split
  · rename_i h
    subst p
    apply Finset.prod_eq_one
    intro i _
    cases h : q i <;> simp [vertex,h]
  · rename_i h
    obtain ⟨i,hi⟩ : ∃ i, q i ≠ p i := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases h₁ : q i <;> cases h₂ : p i <;> simp_all [vertex]

theorem extension_at_vertex (f : Index n → F) (p : Index n) :
    eval (vertex p) (extension f) = f p := by
  classical
  simp [extension, basis_at_vertex]

theorem basis_degree (p : Index n) : (basisPolynomial (F := F) p).totalDegree ≤ n := by
  classical
  unfold basisPolynomial
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      split
      · simp
      · exact (totalDegree_sub _ _).trans (by simp)
    _ = n := by simp

theorem extension_degree (table : Index n → F) : (extension table).totalDegree ≤ n := by
  classical
  unfold extension
  induction (Finset.univ : Finset (Index n)) using Finset.induction_on with
  | empty => simp
  | insert p ps h ih =>
    rw [Finset.sum_insert h]
    apply (totalDegree_add _ _).trans
    exact max_le ((totalDegree_mul _ _).trans (by simpa using (basis_degree (F := F) p))) ih

theorem false_table_nonzero {table : Index n → F} (bad : ∃ p, table p ≠ 0) :
    extension table ≠ 0 := by
  obtain ⟨p,hp⟩ := bad
  intro zero
  apply hp
  rw [← extension_at_vertex table p,zero,map_zero]

theorem false_table_probability [Fintype F] [SampleableType (Fin n → F)] {table : Index n → F}
    (bad : ∃ p, table p ≠ 0) :
    Pr{let r ← $ᵗ (Fin n → F)}[eval r (extension table) = 0] ≤
      (n : ℝ≥0∞)/Fintype.card F :=
  prEvent_eval_eq_zero_univ_le_div _ (false_table_nonzero bad) (extension_degree table)

end RCSModel.Soundness.Zerocheck
