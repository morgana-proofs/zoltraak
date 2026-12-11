module

public import RCSModel.Recursive.Partition
public import RCSModel.Soundness.KeccakMatrix

/-! Honest XMSS-only nodes expose the two canonical zero evaluations. -/

@[expose] public section

namespace RCSModel.Recursive

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Soundness.KeccakMatrix
open Finset

/-- A real tensor entry has source index 1 (affine) or an even index (ordinary column).
Neither can have both least significant coordinates set. -/
theorem neutral_source (tail : List E) (col : Option Nat) :
    Accumulator.eqIndex (1 :: 1 :: tail) (col.elim 1 (2*·)) = 0 := by
  rw [basis_eq]
  cases col with
  | none => simp [eqAt_cons,CharTwo.add_self_eq_zero]
  | some x => simp [eqAt_cons,CharTwo.add_self_eq_zero]

theorem neutral_tensor (k : Standalone.Key) (hx : 1 ≤ k.inputBits) :
    k.matrix (neutral k).tensor.point = 0 := by
  let p := 3+k.outputBits
  let q := k.inputBits-1
  have hd : k.toShape.tensorBits - p - 2 = q+k.componentBits := by
    simp only [Accumulator.Shape.tensorBits,p,q]
    omega
  have len : 1+k.inputBits = 2+q := by dsimp [q]; omega
  have rem : ((neutral k).tensor.point.drop p).take (1+k.inputBits) =
      (1 :: 1 :: List.replicate q 0) := by
    change ((List.replicate p (0 : E) ++ [1,1] ++ List.replicate (k.toShape.tensorBits-p-2) 0).drop p).take _ = _
    let prefixWords := List.replicate p (0 : E)
    let mid := [1,1] ++ List.replicate q (0 : E)
    let suffixWords := List.replicate k.componentBits (0 : E)
    have hp : prefixWords.length = p := List.length_replicate ..
    have hm : mid.length = 1+k.inputBits := by
      simp only [mid,List.length_append,List.length_cons,List.length_nil,List.length_replicate]
      omega
    have rep : List.replicate (q+k.componentBits) (0 : E) = List.replicate q 0 ++ suffixWords := by
      exact List.replicate_add q k.componentBits 0
    rw [hd,rep]
    change ((prefixWords ++ [1,1] ++ (List.replicate q 0 ++ suffixWords)).drop p).take _ = mid
    rw [List.append_assoc, ← List.append_assoc [1,1], ← hp, List.drop_left]
    change (mid ++ suffixWords).take (1+k.inputBits) = mid
    rw [← hm, List.take_left]
  unfold Standalone.Key.matrix
  change sumE (k.allEntries.map (fun e ↦ _)) = 0
  rw [Whir.Complete.sumE_eq]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  change _ * Accumulator.eqIndex (((neutral k).tensor.point.drop p).take (1+k.inputBits)) e.sourceIndex * _ = 0
  rw [rem,Standalone.Entry.sourceIndex,neutral_source,mul_zero,zero_mul]

theorem neutral_keccak (k : Standalone.Key) : Standalone.roundMatrix (neutral k).keccakPoint = 0 := by
  let output := selectorPoint 1600 11
  have ho : output.length = 11 := by simp [output,selectorPoint]
  let input : List E := List.replicate 11 0
  have hi : input.length = 11 := by simp [input]
  change Standalone.roundMatrix (output++input) = 0
  rw [roundMatrix_eq_sparse _ _ ho hi]
  apply Finset.sum_eq_zero
  intro p hp
  unfold columnSum
  rw [← images_sum p (fun j ↦ ((eqKernel output).take 1600).getD j 0)]
  have hpt : output = bitsE 1600 11 := by rfl
  have each (j) (hj : j ∈ images p) :
      ((eqKernel output).take 1600).getD j 0 = 0 := by
    have h := images_lt p (Finset.mem_range.mp hp) j hj
    rw [kernel_at _ ho _ h,hpt,eqAt_bitsE_lt (by decide : 1600 < 2^11) (by omega),ite_eq_right (by omega)]
  rw [List.sum_eq_zero (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact each j hj), zero_mul]

theorem decides_neutral (k : Standalone.Key) (hx : 1 ≤ k.inputBits) : Decides k (neutral k) := by
  refine ⟨rfl,?_,?_,(neutral_tensor k hx).symm,(neutral_keccak k).symm⟩
  · simp only [neutral, List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      Accumulator.Shape.tensorBits]
    omega
  · simp [neutral,selectorPoint]

theorem direct_checked_node (k : Standalone.Key) (hx : 1 ≤ k.inputBits) (rows : List Row)
    (h : ∀ r ∈ rows, Signed r) : ∃ p, Node k rows p ∧ Decides k p :=
  ⟨neutral k,direct_node k rows h,decides_neutral k hx⟩

end RCSModel.Recursive
