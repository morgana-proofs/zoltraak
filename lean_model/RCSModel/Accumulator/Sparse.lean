module

public import RCSModel.Accumulator.Cube
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Sparse multilinear tensors

An entry is a coefficient at one Boolean-cube index. Duplicate entries add,
so this model also describes the stored linear Keccak map without imposing a
canonical sparse representation.
-/
@[expose] public section
namespace RCSModel.Accumulator.TensorSemantics

open LeanVM.Parameters LeanVM.Protocol.Verifier

structure SparseEntry where
  index : Nat
  coefficient : E

/-- Low-bit-first equality basis, in recursive form for algebraic proofs. -/
def basis : List E → Nat → E
  | [], _ => 1
  | r :: rs, index =>
      (if index.testBit 0 then r else 1+r) * basis rs (index/2)

theorem eqIndex_eq_basis (point : List E) (index : Nat) :
    eqIndex point index = basis point index := by
  induction point generalizing index with
  | nil => simp [eqIndex,prodE,basis]
  | cons r rs ih =>
    simp only [eqIndex, List.zipIdx_cons', List.map_cons, List.map_map,
      prodE, ← List.prod_eq_foldl, List.prod_cons, basis]
    congr 1
    rw [← ih]
    simp only [eqIndex,prodE,← List.prod_eq_foldl]
    congr 1
    apply List.map_congr_left
    intro pair _
    simp [Nat.testBit_div_two]

/-- Sparse tensor MLE in the exact equality basis used by the accumulator. -/
def evaluate (entries : List SparseEntry) (point : List E) : E :=
  sumE (entries.map fun entry ↦ entry.coefficient * eqIndex point entry.index)


end RCSModel.Accumulator.TensorSemantics
end
