module

public import RCSModel.Soundness.KeccakInputTable

/-! The two disjoint factors of the input-layer matrix. The low-instance
factor is the active prefix of the 16 RMFE weights. The wire factor is the
same dot product computed by the verifier's native projection. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakInput

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Standalone RCSModel.Accumulator TensorSemantics Finset

def selector (size : Nat) (table : List E) (p : List E) : E :=
  ∑ k ∈ range size, eqIndex p k * table.getD k 0

noncomputable def affineSelector (size : Nat) (table : List E) :
    CoordinateAffine (selector size table) :=
  CoordinateAffine.finSum _ _ fun k ↦ ((MatrixAction.affineIndex k).scale (table.getD k 0)).congr
    fun _ ↦ mul_comm ..

theorem selector_cube (bits size row : Nat) (table : List E) (inside : row < size)
    (bound : size ≤ 2^bits) : selector size table (booleanPoint bits row) = table.getD row 0 := by
  unfold selector
  rw [Finset.sum_congr rfl fun k hk ↦ congrArg (· * table.getD k 0)
    (eqIndex_booleanPoint bits row k (inside.trans_le bound) ((mem_range.mp hk).trans_le bound))]
  simp [ite_mul,Finset.sum_ite_eq',inside]

def linear (m : Nat) (mu weights : List E) (p : List E) : E :=
  selector (2^m) mu (p.take m) * selector 1600 weights (p.drop m)

noncomputable def affineLinear (m : Nat) (mu weights : List E) :
    CoordinateAffine (linear m mu weights) :=
  (affineSelector (2^m) mu).concat (affineSelector 1600 weights) m

theorem linear_cube (m y j : Nat) (mu weights : List E) (inside : j < 1600) :
    linear m mu weights (booleanPoint (m+11) (address m y j)) =
      mu.getD (y%2^m) 0 * weights.getD j 0 := by
  have low : y%2^m < 2^m := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [linear,address,booleanPoint_aligned m 11 _ _ low]
  have cut := booleanPoint_length m (y%2^m)
  have take : (booleanPoint m (y%2^m) ++ booleanPoint 11 j).take m = booleanPoint m (y%2^m) := by
    conv_lhs => arg 1; rw [← cut]
    exact List.take_left
  have drop : (booleanPoint m (y%2^m) ++ booleanPoint 11 j).drop m = booleanPoint 11 j := by
    conv_lhs => arg 1; rw [← cut]
    exact List.drop_left
  rw [take,drop]
  rw [selector_cube _ _ _ _ low le_rfl, selector_cube _ _ _ _ inside (by decide)]

theorem linear_native (m : Nat) (mu weights low wire : List E) (lowWidth : low.length = m)
    (wireWidth : wire.length = 11) (muWidth : 2^m ≤ mu.length) (weightWidth : weights.length = 1600) :
    linear m mu weights (low++wire) =
      multilinearEval (mu.take (2^m)) low * dot weights ((eqKernel wire).take 1600) := by
  subst m
  simp only [linear,List.take_left,List.drop_left,selector,eqIndex_eq_eqAt]
  rw [multilinearEval_eq low _ (by simp [muWidth])]
  have left (i : Nat) (hi : i ∈ range (2^low.length)) :
      (mu.take (2^low.length)).getD i 0 = mu.getD i 0 := by
    simp [List.getD_eq_getElem?_getD,mem_range.mp hi]
  rw [Finset.sum_congr rfl fun i hi ↦ congrArg (eqAt low i * ·) (left i hi)]
  have comm (xs ys : List E) : dot xs ys = dot ys xs := by
    unfold dot
    rw [List.zipWith_comm_of_comm mul_comm]
  rw [comm, ← weightWidth,dot_eqKernel _ _ (by rw [weightWidth,wireWidth]; decide)]

end RCSModel.Soundness.KeccakInput
end
