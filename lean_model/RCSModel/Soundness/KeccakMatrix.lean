module

public import RCSModel.Standalone.Opening
public import RCSModel.Accumulator.Sparse
public import LeanVM.Protocol.Verifier.EqKernel
public import LeanVM.Protocol.Keccak.Linear
public import LeanVM.Protocol.Keccak.Multilinear
public import LeanVM.Protocol.Whir.Complete.Tables

/-! The fixed 1600×1600 Keccak matrix has eleven contributions per input wire.
The native evaluator applies the transpose. Both presentations give the same field functional. -/

@[expose] public section

namespace RCSModel.Soundness.KeccakMatrix

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Finset

/-- Positions of the five copies from one neighboring theta column, after rho and pi. -/
def neighbors (p x z : Nat) (i : Nat) : Nat :=
  rhoPiDst (64 * ((p / 64 % 5 + x) % 5 + 5*i) + ((p % 64 + z) % 64))

/-- Row weights incident to input column p; ordering matches the Rust image enumeration. -/
def columnSum (w : List E) (p : Nat) : E :=
  w.getD (rhoPiDst p) 0 +
    (∑ i ∈ range 5, w.getD (neighbors p 1 0 i) 0) +
    (∑ i ∈ range 5, w.getD (neighbors p 4 1 i) 0)

theorem transpose_column (w : List E) (p : Nat) (hp : p < 1600) :
    (keccakLinearTranspose w).getD p 0 = columnSum w p := by
  rw [keccakLinearTranspose_getD w hp]
  simp [thetaT,colL,gOf,columnSum,neighbors]

theorem roundMatrix_eq_sparse (output input : List E) (ho : output.length = 11) (hi : input.length = 11) :
    Standalone.roundMatrix (output++input) =
      ∑ p ∈ range 1600, columnSum ((eqKernel output).take 1600) p *
        ((eqKernel input).take 1600).getD p 0 := by
  have takeOut : (output++input).take 11 = output := by rw [← ho, List.take_left]
  have dropOut : (output++input).drop 11 = input := by rw [← ho, List.drop_left]
  rw [Standalone.roundMatrix,takeOut,dropOut,Whir.Complete.dot_eq_sum]
  · rw [keccakLinearTranspose_length]
    refine Finset.sum_congr rfl (fun i h ↦ ?_)
    rw [transpose_column _ _ (Finset.mem_range.mp h)]
  · rw [keccakLinearTranspose_length,List.length_take,eqKernel_length,hi]
    decide

open RCSModel.Accumulator.TensorSemantics

theorem basis_eq (pt : List E) (i : Nat) : Accumulator.eqIndex pt i = eqAt pt i := by
  rw [eqIndex_eq_basis]
  induction pt generalizing i with
  | nil => rfl
  | cons r rs ih => simp only [basis,eqAt_cons, Nat.mod_two_eq_one_iff_testBit_zero, ih]

def images (p : Nat) : List Nat :=
  rhoPiDst p :: ((List.ofFn fun i : Fin 5 ↦ neighbors p 1 0 i) ++
    (List.ofFn fun i : Fin 5 ↦ neighbors p 4 1 i))

def entries : List SparseEntry :=
  (List.ofFn fun p : Fin 1600 ↦ (images p).map fun j ↦ (⟨j + 2048*p.val, 1⟩ : SparseEntry)).flatten

theorem images_lt (p : Nat) (hp : p < 1600) (j : Nat) (hj : j ∈ images p) : j < 1600 := by
  simp only [images, List.mem_cons, List.mem_append, List.mem_ofFn] at hj
  rcases hj with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact rhoPiDst_lt hp
  all_goals
    apply rhoPiDst_lt
    have h := i.isLt
    omega

theorem images_sum (p : Nat) (f : Nat → E) :
    ((images p).map f).sum = f (rhoPiDst p) +
      (∑ i ∈ range 5, f (neighbors p 1 0 i)) +
      (∑ i ∈ range 5, f (neighbors p 4 1 i)) := by
  simp only [images,List.map_cons,List.map_append,List.sum_cons,List.sum_append,List.map_ofFn,
    List.sum_ofFn,Function.comp_apply,add_assoc]
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ f (neighbors p 1 0 i)),
      ← Fin.sum_univ_eq_sum_range (fun i ↦ f (neighbors p 4 1 i))]

theorem entry_basis (l r : List E) (h : l.length = 11) (p j : Nat) (hj : j < 1600) :
    Accumulator.eqIndex (l++r) (j+2048*p) = eqAt l j * eqAt r p := by
  rw [basis_eq,eqAt_append,h,eqAt_mod l (j+2048*p),h]
  have hm : (j+2048*p)%2048 = j := by omega
  have hd : (j+2048*p)/2048 = p := by omega
  change eqAt l ((j+2048*p)%2048) * eqAt r ((j+2048*p)/2048) = _
  rw [hm,hd]

theorem kernel_at (pt : List E) (h : pt.length = 11) (j : Nat) (hj : j < 1600) :
    ((eqKernel pt).take 1600).getD j 0 = eqAt pt j := by
  have inWidth : j < 2^pt.length := by rw [h]; omega
  calc
    _ = (eqKernel pt).getD j 0 := by simp [List.getD_eq_getElem?_getD, hj]
    _ = _ := (eqKernel_getD pt j).trans (by simp [inWidth])


/-- Evaluation in the accumulator's sparse tensor representation gives exactly the standalone
matrix decision, with row as the low eleven coordinates and column as the high eleven. -/
theorem sparse_evaluate (output input : List E) (ho : output.length = 11) (hi : input.length = 11) :
    evaluate entries (output++input) = Standalone.roundMatrix (output++input) := by
  rw [roundMatrix_eq_sparse output input ho hi, ← Fin.sum_univ_eq_sum_range]
  simp only [evaluate, entries, Whir.Complete.sumE_eq, List.map_flatten, List.sum_flatten,
    List.map_map, List.map_ofFn, List.sum_ofFn, Function.comp_def, one_mul]
  apply Finset.sum_congr rfl
  intro col _
  have hp := col.isLt
  rw [kernel_at _ hi _ hp]
  let w := (eqKernel output).take 1600
  have perColumn :
      ((images col).map (fun j ↦ Accumulator.eqIndex (output++input) (j+2048*col.val))).sum =
      ((images col).map (fun j ↦ w.getD j 0 * eqAt input col)).sum := by
    congr 1
    apply List.map_congr_left
    intro j hj
    have valid := images_lt col hp j hj
    rw [entry_basis _ _ ho _ _ valid, ← kernel_at _ ho _ valid]
  change ((images col).map (fun j ↦ Accumulator.eqIndex (output++input) (j+2048*col.val))).sum = _
  rw [perColumn,images_sum, columnSum]
  simp only [add_mul,Finset.sum_mul,w]

end RCSModel.Soundness.KeccakMatrix
