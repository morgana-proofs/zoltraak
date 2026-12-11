module

public import RCSModel.Accumulator.WeightsAtCube
public import LeanVM.Protocol.EndToEnd.Front.RingFidelity
import LeanVM.ToMathlib.Finset

/-! Boolean-cube enumeration in the low-bit-first ordering of the committed
tables and the pinned multilinear extension evaluator. -/
@[expose] public section
namespace RCSModel.Accumulator.Cube

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open RCSModel.Accumulator.TensorSemantics

theorem sum_indices (n : Nat) (f : List E → E) :
    Cube.sum n f = ∑ i ∈ Finset.range (2^n), f (booleanPoint n i) := by
  induction n generalizing f with
  | zero => simp [Cube.sum,booleanPoint]
  | succ n ih =>
    simp only [Cube.sum,ih,pow_succ,show 2^n*2 = 2*2^n by omega,Finset.sum_range_two_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have d : (2*i+1)/2 = i := by omega
    simp [booleanPoint,Nat.testBit_zero,d,Nat.mul_div_cancel_left i (by decide : 0 < 2)]

theorem table_at_index (bits row : Nat) (fits : row < 2^bits) (v : Nat → E) :
    (∑ i ∈ Finset.range (2^bits), v i * eqEval (boolPoint bits i) (booleanPoint bits row)) = v row := by
  have pick (i : Nat) (hi : i < 2^bits) :
      eqEval (boolPoint bits i) (booleanPoint bits row) = if i = row then 1 else 0 := by
    have h := Front.eqEval_boolPoint_eqAt (booleanPoint bits row) i
    rw [booleanPoint_length,← eqIndex_eq_eqAt,TensorSemantics.eqEval_comm] at h
    exact h.trans (eqIndex_booleanPoint bits row i fits hi)
  calc
    _ = ∑ i ∈ Finset.range (2^bits), v i * (if i=row then 1 else 0) :=
      Finset.sum_congr rfl fun i hi ↦ congrArg (v i * ·) (pick i (Finset.mem_range.mp hi))
    _ = v row := by simp [mul_ite,fits]

end RCSModel.Accumulator.Cube
end
