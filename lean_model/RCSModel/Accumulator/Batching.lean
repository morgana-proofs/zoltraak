module

public import RCSModel.Accumulator.Bounds
public import VCVio.EvalDist.ProbabilityBounds

/-! Independent random-linear batching of an arbitrary fixed error vector. -/
@[expose] public section
namespace RCSModel.Accumulator.Batching

open OracleComp
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

def linear {n : Nat} (errors weights : Fin n → F) : F := ∑ i, weights i*errors i

omit [Fintype F] [DecidableEq F] [SampleableType F] in
theorem linear_snoc {n : Nat} (errors : Fin (n+1) → F) (weights : Fin n → F) (last : F) :
    linear errors (Fin.snoc weights last) = linear (fun i ↦ errors i.castSucc) weights +
      last*errors (Fin.last n) := by
  rw [linear,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,linear]

/-- A nonzero error vector survives a single random-linear batch except with
probability at most one inverse field size. All coefficients are independently
uniform; no fixed choice of all the other coefficients is assumed. -/
theorem affine_collision_probability_le (bias : F) (n : Nat) (errors : Fin n → F)
    (nonzero : ∃ i, errors i ≠ 0) :
    Pr{let weights ← $ᵗ (Fin n → F)}[bias + linear errors weights = 0] ≤ 1/(Fintype.card F : ENNReal) := by
  induction n with
  | zero => obtain ⟨i,_⟩ := nonzero; exact Fin.elim0 i
  | succ n ih =>
    by_cases last : errors (Fin.last n) = 0
    · have earlier : ∃ i : Fin n, errors i.castSucc ≠ 0 := by
        obtain ⟨i,hi⟩ := nonzero
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
        · exact ⟨j,hi⟩
        · exact False.elim (hi last)
      have bound := SampleableType.prEvent_uniformSample_finSnoc_le_add
        (event := fun weights : Fin (n+1) → F ↦ bias + linear errors weights = 0)
        (bad := fun weights : Fin n → F ↦ bias + linear (fun i ↦ errors i.castSucc) weights = 0)
        (ε := 0) (fun weights wrong ↦ by
          simp only [linear_snoc,last,mul_zero,add_zero]
          simp only [wrong,prEvent_false]
          exact le_rfl)
      have b : Pr{let weights ← $ᵗ (Fin (n+1) → F)}[bias + linear errors weights = 0] ≤
          Pr{let weights ← $ᵗ (Fin n → F)}[bias + linear (fun i ↦ errors i.castSucc) weights = 0] := by
        simpa only [add_zero] using bound
      exact b.trans (ih _ earlier)
    · have bound := SampleableType.prEvent_uniformSample_finSnoc_le_add
        (event := fun weights : Fin (n+1) → F ↦ bias + linear errors weights = 0)
        (bad := fun _ : Fin n → F ↦ False)
        (ε := 1/(Fintype.card F : ENNReal)) (fun weights _ ↦ by
          simp only [linear_snoc]
          simpa only [add_assoc,add_left_comm,add_comm] using Algebra.cancelling_weight_probability_le
            (errors (Fin.last n)) (bias + linear (fun i ↦ errors i.castSucc) weights) last)
      simpa only [prEvent_false,zero_add] using bound

theorem collision_probability_le (n : Nat) (errors : Fin n → F) (nonzero : ∃ i, errors i ≠ 0) :
    Pr{let weights ← $ᵗ (Fin n → F)}[linear errors weights = 0] ≤ 1/(Fintype.card F : ENNReal) := by
  simpa only [zero_add] using affine_collision_probability_le (0 : F) n errors nonzero

end RCSModel.Accumulator.Batching
end
