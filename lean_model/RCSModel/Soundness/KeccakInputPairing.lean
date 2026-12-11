module

public import RCSModel.Soundness.KeccakInputWeights

/-! At Boolean addresses, applying the final sumcheck's linear factor to
the two input states selects precisely one low-instance and one wire weight. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakInput

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Standalone RCSModel.Accumulator TensorSemantics Finset

private theorem cubeSum (bits : Nat) (rows : Finset Nat) (f : Nat → List E → E) :
    Cube.sum bits (fun p ↦ ∑ i ∈ rows, f i p) = ∑ i ∈ rows, Cube.sum bits (f i) := by
  induction rows using Finset.induction_on with
  | empty => simp
  | insert i rows hi ih => simp only [Finset.sum_insert hi,cube_sum_add,ih]

def summand (m : Nat) (mu weights high : List E) (h : E) (st : States) (p : List E) : E :=
  linear m mu weights p * read m high h st p

def pairing (m : Nat) (mu weights high : List E) (h : E) (st : States) : E :=
  ∑ y ∈ range (2^(m+high.length)), eqIndex high (y/2^m) *
    ∑ j ∈ range 1600, mixed st h y j * (mu.getD (y%2^m) 0 * weights.getD j 0)

theorem sum_eq_pairing (m : Nat) (mu weights high : List E) (h : E) (st : States) :
    Cube.sum (m+11) (summand m mu weights high h st) = pairing m mu weights high h st := by
  let f := linear m mu weights
  have term (y j : Nat) (p : List E) :
      f p * (eqIndex high (y/2^m) * (mixed st h y j * eqIndex p (address m y j))) =
        (eqIndex high (y/2^m)*mixed st h y j) * (f p*basis p (address m y j)) := by
    rw [eqIndex_eq_basis p]
    ring
  change Cube.sum (m+11) (fun p ↦ f p * read m high h st p) = _
  simp only [read,Finset.mul_sum,term]
  rw [cubeSum]
  apply sum_congr rfl
  intro y _
  change Cube.sum _ (fun p ↦ ∑ j ∈ range 1600, _) = _
  rw [cubeSum,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [cube_sum_scale,cube_basis_select]
  dsimp only [f]
  rw [linear_cube _ _ _ _ _ (mem_range.mp hj)]
  ring

end RCSModel.Soundness.KeccakInput
end
