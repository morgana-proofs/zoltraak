module

public import RCSModel.Soundness.LowBatch
public import RCSModel.Soundness.RMFE
public import RCSModel.Accumulator.CubeEnumeration

/-! The initial RMFE message for ordinary Boolean gates. Projection of the
honest aggregate reconstructs the sixteen Boolean residuals of each row.
Its evaluation at the packing challenge gives the operands that the four
low-coordinate rounds bind to the committed candidate. -/
@[expose] public section
namespace RCSModel.Soundness.PackedRows

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Accumulator RCSModel.Soundness.LowRounds RCSModel.Soundness.MatrixAction
open RCSModel.Accumulator.TensorSemantics (booleanPoint)
open Finset Polynomial
open scoped Polynomial

def lane (s : Standalone.Layout) (w : Nat → UInt64) (g : Standalone.GateResult)
    (ch : Fin 8) (i : Nat) : E :=
  channelValue s w {g with instances := booleanPoint 4 i ++ g.instances} ch

theorem packed_operand (s : Standalone.Layout) (w : Nat → UInt64) (g : Standalone.GateResult)
    (ch : Fin 8) (xi : E) :
    (RMFE.packed (lane s w g ch)).eval xi = bitTotal s w g (keccakInstanceWeights xi) ch := by
  rw [RMFE.packed,Polynomial.eval_finsetSum,bitTotal,Cube.sum_indices]
  apply Finset.sum_congr rfl
  intro i hi
  have atLane : GateTail.laneWeight (keccakInstanceWeights xi) (booleanPoint 4 i) =
      (keccakInstanceWeights xi).getD i 0 :=
    Cube.table_at_index 4 i (mem_range.mp hi) _
  rw [Polynomial.eval_mul,Polynomial.eval_C,atLane,keccakInstanceWeights_getD xi (mem_range.mp hi)]
  exact mul_comm _ _

theorem packed_one (xi : E) : (RMFE.packed fun _ ↦ 1).eval xi = sumE (keccakInstanceWeights xi) := by
  simp only [RMFE.packed,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,one_mul]
  exact (kappa_eq xi).symm

noncomputable def rowPolynomial (s : Standalone.Layout) (w : Nat → UInt64) (g : Standalone.GateResult) : E[X] :=
  RMFE.residual (lane s w g 3) (lane s w g 4) (lane s w g 5)

noncomputable def aggregate {ι : Type} (rows : Finset ι) (weight : ι → E)
    (g : ι → Standalone.GateResult) (s : Standalone.Layout) (w : Nat → UInt64) : E[X] :=
  ∑ r ∈ rows, C (weight r) * rowPolynomial s w (g r)

theorem degree {ι : Type} (rows : Finset ι) (weight : ι → E)
    (g : ι → Standalone.GateResult) (s : Standalone.Layout) (w : Nat → UInt64) :
    (aggregate rows weight g s w).natDegree ≤ 46 := by
  apply natDegree_sum_le_of_forall_le
  intro r _
  exact (natDegree_C_mul_le _ _).trans (RMFE.residual_degree _ _ _)

theorem evaluate {ι : Type} (rows : Finset ι) (weight : ι → E)
    (g : ι → Standalone.GateResult) (s : Standalone.Layout) (w : Nat → UInt64) (xi : E) :
    let mu := keccakInstanceWeights xi
    (aggregate rows weight g s w).eval xi = ∑ r ∈ rows, weight r *
      (bitTotal s w (g r) mu 3 * bitTotal s w (g r) mu 4 + sumE mu * bitTotal s w (g r) mu 5) := by
  simp only [aggregate,rowPolynomial,RMFE.residual,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_add,Polynomial.eval_C,packed_operand,packed_one]

theorem projection {ι : Type} (rows : Finset ι) (weight : ι → E)
    (g : ι → Standalone.GateResult) (s : Standalone.Layout) (w : Nat → UInt64)
    (mu coeff : List E) (width : mu.length = 16)
    (matchesPoly : ∀ i < 47, coeff.getD i 0 = (aggregate rows weight g s w).coeff i) :
    Standalone.projection mu coeff = ∑ i ∈ range 16, mu.getD i 0 *
      ∑ r ∈ rows, weight r * (lane s w (g r) 3 i * lane s w (g r) 4 i + lane s w (g r) 5 i) := by
  rw [Standalone.projection,projected_eq _ _ width _ matchesPoly]
  apply Finset.sum_congr rfl
  intro i hi
  rw [aggregate,projE_sum]
  apply congrArg (mu.getD i 0 * ·)
  exact Finset.sum_congr rfl fun r _ ↦ by rw [projE_C_mul,rowPolynomial,RMFE.residual_projection _ _ _ i (mem_range.mp hi)]

end RCSModel.Soundness.PackedRows
end
