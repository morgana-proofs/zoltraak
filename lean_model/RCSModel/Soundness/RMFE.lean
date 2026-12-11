module

public import RCSModel.Standalone.Keccak
public import LeanVM.Protocol.Keccak.Rmfe
public import RCSModel.Accumulator.Bounds
public import LeanVM.Protocol.Field

/-! The packed Boolean gate uses the donor's exact projection and embedding tables. Its
polynomial reduces the sixteen ordinary residuals with a weighted dot product. -/

@[expose] public section

namespace RCSModel.Soundness.RMFE

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset Polynomial
open scoped Polynomial ENNReal
open OracleComp

noncomputable def packed (v : Nat → E) : E[X] := ∑ i ∈ range 16, C (v i) * embP i

/-- Multiplication by the packed all-ones vector places the additive operand in the same
product basis as the two multiplicative operands. -/
noncomputable def residual (a b c : Nat → E) : E[X] :=
  packed a * packed b + packed (fun _ ↦ 1) * packed c

theorem residual_projection (a b c : Nat → E) (i : Nat) (hi : i < 16) :
    projE (rmfeProject.getD i 0) (residual a b c) = a i * b i + c i := by
  simp only [residual,packed,projE_add,projE_bilin hi,one_mul]

theorem projected_residual (mu coeff : List E) (hmu : mu.length = 16) (a b c : Nat → E)
    (h : ∀ i < 47, coeff.getD i 0 = (residual a b c).coeff i) :
    Standalone.projection mu coeff = ∑ i ∈ range 16, mu.getD i 0 * (a i * b i + c i) := by
  rw [Standalone.projection, projected_eq _ _ hmu _ h]
  exact Finset.sum_congr rfl fun i hi ↦ congrArg (_ * ·) (residual_projection _ _ _ i (mem_range.mp hi))

theorem packed_degree (v : Nat → E) : (packed v).natDegree ≤ 23 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (embP_natDegree i)

theorem residual_degree (a b c : Nat → E) : (residual a b c).natDegree ≤ 46 := by
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_mul_le ..).trans (Nat.add_le_add (packed_degree a) (packed_degree b)))
    ((natDegree_mul_le ..).trans (Nat.add_le_add (packed_degree _) (packed_degree c)))

/-- A different advertised polynomial of the allowed length can match the fixed honest
residual at at most 46 of the possible next challenges. -/
theorem false_residual_probability (a b c : Nat → E) (reported : E[X]) (deg : reported.natDegree ≤ 46)
    (wrong : reported ≠ residual a b c) :
    Pr{let r ← $ᵗ E}[reported.eval r = (residual a b c).eval r] ≤ 46/(Fintype.card E : ℝ≥0∞) := by
  apply (SampleableType.prEvent_uniformSample_le_div_iff (c := 46) _).mpr
  exact Accumulator.Algebra.round_bad_card_le _ _ wrong deg (residual_degree a b c)

end RCSModel.Soundness.RMFE
