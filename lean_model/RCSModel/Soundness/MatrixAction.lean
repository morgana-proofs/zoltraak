module

public import RCSModel.Extraction.RowWeights
public import RCSModel.Soundness.KeyShape
public import RCSModel.Accumulator.WeightsAtCube

/-! Applying the standalone verifier's matrix to witness columns on the
Boolean cube. The affine constant occupies source index one; physical column
j occupies index 2j. Summing over these coordinates recovers sparse matvec. -/

@[expose] public section
namespace RCSModel.Soundness.MatrixAction

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator
open Accumulator.TensorSemantics Extraction.PermCS Extraction.PermCS.NativeAgreement

def augmented (read : Nat → E) (index : Nat) : E :=
  if index = 1 then 1 else if index%2 = 0 then read (index/2) else 0

theorem augmented_entry (read : Nat → E) (e : Standalone.Entry) :
    augmented read e.sourceIndex = e.column.elim 1 read := by
  cases h : e.column with
  | none => simp [augmented,Entry.sourceIndex,h]
  | some i =>
    have different : 2*i ≠ 1 := by omega
    simp [augmented,Entry.sourceIndex,h,different]

private theorem matrix_axes (k : Standalone.Key) (ch row src cmp : List E)
    (hc : ch.length = 3) (hr : row.length = k.outputBits) (hs : src.length = 1+k.inputBits) :
    k.matrix (ch++(row++(src++cmp))) = (k.allEntries.map fun e ↦ e.coefficient * eqIndex ch e.channel *
      eqIndex row e.row * eqIndex src e.sourceIndex * eqIndex cmp e.component).sum := by
  have drop : (ch++(row++(src++cmp))).drop (ch.length+row.length) = src++cmp := by
    rw [← List.drop_drop,List.drop_left,List.drop_left]
  simp only [Key.matrix,drop,← hc,← hr,← hs,List.take_left,List.drop_left,sumE,← List.sum_eq_foldl]

private theorem one_entry (k : Standalone.Key) (e : Standalone.Entry)
    (srcBound : e.sourceIndex < 2^(1+k.inputBits)) (cmpBound : e.component < 2^k.componentBits)
    (ch row : List E) (read : Nat → Nat → E) (componentWeight : Nat → E) :
    (∑ z : Fin (2^k.componentBits), ∑ j : Fin (2^(1+k.inputBits)),
      (e.coefficient * eqIndex ch e.channel * eqIndex row e.row *
        eqIndex (booleanPoint (1+k.inputBits) j.val) e.sourceIndex *
        eqIndex (booleanPoint k.componentBits z.val) e.component) * augmented (read z.val) j.val *
        componentWeight z.val) =
    weighted (fun z s r ↦ eqIndex ch s * eqIndex row r * componentWeight z) read e := by
  let zi : Fin (2^k.componentBits) := ⟨e.component,cmpBound⟩
  let ji : Fin (2^(1+k.inputBits)) := ⟨e.sourceIndex,srcBound⟩
  have keyZ (z : Fin (2^k.componentBits)) : e.component = z.val ↔ z = zi := by simp [zi,Fin.ext_iff,eq_comm]
  have keyJ (j : Fin (2^(1+k.inputBits))) : e.sourceIndex = j.val ↔ j = ji := by simp [ji,Fin.ext_iff,eq_comm]
  simp_rw [eqIndex_booleanPoint _ _ _ (Fin.isLt _) srcBound,
    eqIndex_booleanPoint _ _ _ (Fin.isLt _) cmpBound,keyZ,keyJ]
  simp only [mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp [zi,ji,augmented_entry,weighted,sparseValue,mul_comm,mul_left_comm,mul_assoc]

/-- This is an identity for an arbitrary (including dishonest) proposed
witness and arbitrary target point. It uses the matrix computed by the
standalone verifier, with both ordinary and exceptional sparse entries. -/
theorem matvec (k : Standalone.Key) (valid : k.admissible = true) (ch row : List E)
    (hc : ch.length = 3) (hr : row.length = k.outputBits)
    (read : Nat → Nat → E) (componentWeight : Nat → E) :
    (∑ z : Fin (2^k.componentBits), ∑ j : Fin (2^(1+k.inputBits)),
      k.matrix (ch ++ (row ++ (booleanPoint (1+k.inputBits) j.val ++ booleanPoint k.componentBits z.val))) *
        augmented (read z.val) j.val * componentWeight z.val) =
    (k.allEntries.map (weighted (fun z s r ↦ eqIndex ch s * eqIndex row r * componentWeight z) read)).sum := by
  simp_rw [matrix_axes k _ _ _ _ hc hr (booleanPoint_length _ _)]
  have bounded : ∀ e ∈ k.allEntries, e.sourceIndex < 2^(1+k.inputBits) ∧ e.component < 2^k.componentBits :=
    fun e mem ↦ ⟨(KeyShape.admissible_entries k valid e mem).2,(KeyShape.selector_bounds k valid e mem).1⟩
  generalize k.allEntries = entries at bounded ⊢
  induction entries with
  | nil => simp
  | cons e es ih =>
    have bounds := bounded e (by simp)
    have rest := ih (fun e' mem ↦ bounded e' (List.mem_cons_of_mem e mem))
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,rest,
      one_entry k e bounds.1 bounds.2]

/-- For a successfully loaded native key the matrix action splits over the
actual source programs' compiled ordinary row lists and the exceptional
Keccak receipts. The component weights may isolate any individual ID. -/
theorem certified_matvec {source : CheckedProgram} {k : Standalone.Key}
    (cert : Certificate source k) (valid : k.admissible = true) (ch row : List E)
    (hc : ch.length = 3) (hr : row.length = k.outputBits)
    (read : Nat → Nat → E) (componentWeight : Nat → E) :
    let term := weighted (fun z s r ↦ eqIndex ch s * eqIndex row r * componentWeight z) read
    (∑ z : Fin (2^k.componentBits), ∑ j : Fin (2^(1+k.inputBits)),
      k.matrix (ch ++ (row ++ (booleanPoint (1+k.inputBits) j.val ++ booleanPoint k.componentBits z.val))) *
        augmented (read z.val) j.val * componentWeight z.val) =
    (source.data.components.toList.zipIdx.map (fun (c,id) ↦ match c with
      | .keccak => 0
      | .r1cs data => match k.components[id]? with
        | none => 0
        | some layout => ((lowerComponent id (2^(log2Ceil k.tupleWords)) data layout).map term).sum)).sum +
    ((fixedEntries source).map term).sum := by
  dsimp only
  rw [matvec k valid ch row hc hr,cert.allEntries_eq,List.map_append,List.sum_append]
  apply congrArg (· + _)
  unfold entries
  rw [flat_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨c,id⟩ _
  cases c with
  | keccak => rfl
  | r1cs data => dsimp only; cases k.components[id]? <;> rfl

end RCSModel.Soundness.MatrixAction
