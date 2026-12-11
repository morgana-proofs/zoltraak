module

public import RCSModel.Soundness.ScheduledTerminal
public import RCSModel.Soundness.Support
public import RCSModel.Extraction.RowWeights

/-! The dense commitment fixes a scalar at every Boolean source coordinate.
At a live instance, the authenticated channel is the corresponding sparse
affine row. A bus slot sums its tuple-word rows with the actual gamma vector. -/
@[expose] public section
namespace RCSModel.Soundness.GateCube

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier CompPoly CMlPolynomialEval
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics
open RCSModel.Extraction.PermCS.NativeAgreement
open ScheduledChannels MatrixAction Opening Tiling

theorem point_vector {n : Nat} (y : Fin (2^n)) :
    booleanPoint n y.val = (boolVec y : Vector E n).toList := by
  rw [← EndToEnd.Front.boolPoint_eq_toList_boolVec]
  generalize y.val=i
  clear y
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [Whir.Complete.boolPoint_succ,booleanPoint,ih]

theorem kernel_at {n : Nat} (v : Fin (2^n)) (i : Nat) :
    (eqKernel (booleanPoint n v.val)).getD i 0 = if i=v.val then 1 else 0 := by
  rw [KeccakGkr.eqKernel_getD,booleanPoint_length,← eqIndex_eq_eqAt]
  by_cases inside : i<2^n
  · simp [inside,eqIndex_booleanPoint n v.val i v.isLt inside]
  · have ne : i ≠ v.val := fun same ↦ inside (same ▸ v.isLt)
    simp [inside,ne]

def scalar (s : Standalone.Layout) (w : Nat → UInt64) (y z j : Nat) : E :=
  R1CSKeccakPermCS.F64_to_F128 (localWord s w y z j) + bitEmbedding (localBit s w y z j)

theorem entry_at (s : Standalone.Layout) (valid : s.valid=true) (key : s.key.admissible=true)
    (w : Nat → UInt64) (y : Fin (2^s.header.instanceBits.toNat)) (z a t gamma : List E)
    (e : Standalone.Entry) (inside : e.component<2^s.key.componentBits) :
    entryRead s w (rows (booleanPoint s.header.instanceBits.toNat y) z a t gamma []) e =
      e.column.elim (if y.val < (s.statement.counts.getD e.component 0).toNat then 1 else 0)
        (scalar s w y.val e.component) := by
  cases col : e.column with
  | none =>
    have at_ := support_at s valid key y ⟨e.component,inside⟩
    simpa only [entryRead,rows,col,Option.elim_none,← point_vector] using at_
  | some j =>
    simpa only [entryRead,rows,col,Option.elim_some,scalar,cubeLocal] using
      ordinaryRead_frame valid w j y.val e.component

def rowWeight (s : Standalone.Layout) (z ch a t : Nat) (gamma : List E) (ec es er : Nat) : E :=
  if ec=z ∧ es=ch then
    if ch<6 then if er=a then 1 else 0
    else gamma.getD (er%2^(log2Ceil s.key.tupleWords)) 0 *
      (if er/2^(log2Ceil s.key.tupleWords)=t then 1 else 0)
  else 0

theorem live_channel (s : Standalone.Layout) (valid : s.valid=true) (key : s.key.admissible=true)
    (w : Nat → UInt64) (ch : Fin 8) (y : Fin (2^s.header.instanceBits.toNat))
    (z : Fin (2^s.key.componentBits)) (a : Fin (2^s.key.outputBits)) (t : Fin (2^s.key.slotBits))
    (gamma : List E) (live : y.val < (s.statement.counts.getD z.val 0).toNat) :
    channelValue s w (rows (booleanPoint s.header.instanceBits.toNat y) (booleanPoint s.key.componentBits z) (booleanPoint s.key.outputBits a) (booleanPoint s.key.slotBits t) gamma []) ch =
      (s.key.allEntries.map (weighted (rowWeight s z ch a t gamma) (scalar s w y))).sum := by
  unfold channelValue
  apply congrArg List.sum
  apply List.map_congr_left
  intro e member
  have inside := (KeyShape.selector_bounds s.key key e member).1
  rw [entry_at s valid key w _ _ _ _ _ e inside]
  simp only [weighted,rowWeight,sparseValue,rowCoefficient,rows,kernel_at a,kernel_at t,kernel_at z]
  by_cases side : e.channel=ch
  · subst ch
    by_cases comp : e.component=z.val
    · by_cases first : e.channel.val<3
      · have second : e.channel.val < 6 := by omega
        simp only [comp,live,first,second,ite_true,true_and,and_self,mul_one]; ring
      · by_cases second : e.channel.val<6 <;>
          simp only [comp,live,first,second,ite_true,ite_false,true_and,and_self,mul_one] <;> ring
    · simp [comp]
  · have ne : e.channel.val ≠ ch.val := fun eq ↦ side (Fin.ext eq)
    simp [side,ne]

end RCSModel.Soundness.GateCube
end
