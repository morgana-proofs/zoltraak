module

public import RCSModel.Soundness.GateOpening
public import RCSModel.Accumulator.ProgramTensor

/-! The initial target of the full commitment suffix is a sparse matrix application to the
virtual witness. Component and row weights are the exact native selector tables. -/

@[expose] public section
namespace RCSModel.Soundness.MatrixAction

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator
open RCSModel.Accumulator.TensorSemantics RCSModel.Soundness.Opening

def selectedEntries (k : Key) (g : GateResult) : List SparseEntry :=
  k.allEntries.map fun e ↦ ⟨e.sourceIndex + 2^(1+k.inputBits)*e.component, fixedCoefficient k g e⟩

theorem selectedMatrix (k : Key) (valid : k.admissible = true) (g : GateResult) (p : List E)
    (length : p.length = 1+k.inputBits+k.componentBits) :
    matrixAt k g p = evaluate (selectedEntries k g) p := by
  rw [← matrixAt_terms,evaluate,selectedEntries,List.map_map]
  apply congrArg sumE
  apply List.map_congr_left
  intro e mem
  have src := (KeyShape.admissible_entries k valid e mem).2
  have comp := (KeyShape.selector_bounds k valid e mem).1
  have width : (p.drop (1+k.inputBits)).length = k.componentBits := by simp [length]
  simp only [matrixEntry,Function.comp_apply]
  rw [kernelAt_eqIndex _ _ (width ▸ comp),split_basis p _ _ _ (by omega) src]

/-- The sumcheck target equals the sparse sum of one selected witness/constant read per
actual matrix entry, including the implicit Keccak receipts in `allEntries`. -/
theorem contraction_target {s : Standalone.Layout} (valid : s.key.admissible = true)
    (words : Nat → UInt64) (g : GateResult) :
    let n := 1+s.key.inputBits+s.key.componentBits
    Cube.sum n (contractionTerm s words g) =
      contraction (selectedEntries s.key g) n (augmentedRead s words g.instances) := by
  dsimp only
  rw [contraction_eq_cube]
  refine cube_sum_congr _ _ _ ?_
  intro p length
  rw [contractionTerm,selectedMatrix _ valid g p length,mul_comm]

/-- An affine entry reads the live-instance selector. A witness entry reads its named
wire in the same component at the gate's already fixed instance point. -/
def entryRead (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (e : Entry) : E :=
  let z := booleanPoint s.key.componentBits e.component
  e.column.elim (s.support g.instances z) fun j ↦
    ordinaryRead s w ⟨booleanPoint s.key.inputBits j,g.instances,z⟩

theorem augmented_entry_read (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (e : Entry)
    (bounded : e.sourceIndex < 2^(1+s.key.inputBits)) :
    augmentedRead s w g.instances (booleanPoint (1+s.key.inputBits+s.key.componentBits)
      (e.sourceIndex + 2^(1+s.key.inputBits)*e.component)) = entryRead s w g e := by
  let x := s.key.inputBits
  let z := booleanPoint s.key.componentBits e.component
  rw [booleanPoint_aligned _ _ _ _ bounded]
  have split (a : E) (i : Nat) :
      augmentedRead s w g.instances ((a::booleanPoint x i)++z) =
        (1+a)*ordinaryRead s w ⟨booleanPoint x i,g.instances,z⟩ +
          a*eqIndex (booleanPoint x i) 0 * s.support g.instances z := by
    have hx := booleanPoint_length x i
    simp only [augmentedRead,contractionPoint,List.cons_append,List.headD_cons,List.drop_succ_cons,
      List.drop_zero]
    rw [show s.key.inputBits = (booleanPoint x i).length from hx.symm,List.take_left,List.drop_left]
  cases col : e.column with
  | none =>
    simp only [entryRead,col,Option.elim_none,Entry.sourceIndex,Nat.add_comm 1 s.key.inputBits,
      booleanPoint,Nat.testBit_zero,decide_true,ite_true] at *
    simpa [split,eqIndex_booleanPoint_zero,CharTwo.add_self_eq_zero] using
      (split (1:E) 0)
  | some j =>
    simp only [entryRead,col,Option.elim_some,Entry.sourceIndex,Nat.add_comm 1 s.key.inputBits,
      booleanPoint,Nat.testBit_zero] at *
    simpa [split,Nat.mul_comm 2 j] using (split (0:E) j)

theorem sparse_target {s : Standalone.Layout} (valid : s.key.admissible = true)
    (w : Nat → UInt64) (g : GateResult) :
    Cube.sum (1+s.key.inputBits+s.key.componentBits) (contractionTerm s w g) =
      sumE (s.key.allEntries.map fun e ↦ fixedCoefficient s.key g e * entryRead s w g e) := by
  rw [contraction_target valid,contraction,selectedEntries,List.map_map]
  apply congrArg sumE
  apply List.map_congr_left
  intro e he
  exact congrArg (fixedCoefficient s.key g e * ·) (augmented_entry_read s w g e
    (KeyShape.admissible_entries s.key valid e he).2)

end RCSModel.Soundness.MatrixAction
end
