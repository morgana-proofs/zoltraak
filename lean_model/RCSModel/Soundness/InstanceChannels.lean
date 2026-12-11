module

public import RCSModel.Soundness.BusChildren

/-! Dependence of the eight real operand channels on the instance point. The
instance bits used to index a tile and those used to select it are disjoint.
Consequently multiplying those factors still gives a multilinear polynomial. -/
@[expose] public section
namespace RCSModel.Soundness.MatrixAction

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator
open RCSModel.Accumulator.TensorSemantics RCSModel.Soundness.Opening RCSModel.Soundness.Tiling
open RCSModel.Soundness.BusSlot Polynomial

private theorem live_instance_line (before after : List E) (n : Nat) :
    LinearOnSlot (fun x ↦ liveWeight (before ++ x::after) n) := by
  let acc := before.zipIdx.foldl (padStep n) 1
  have split : LinearOnSlot (fun x ↦ padStep n acc (x,before.length)) := by
    intro x
    dsimp only [padStep]
    ring
  have tail := fold_line n (after.zipIdx (before.length+1)) _ split
  have line := (LinearOnSlot.const 1).add (tail.scale
    (1 + eOfNat ((n >>> (before.length + (after.length + 1))) % 2)))
  simp only [liveWeight,paddingWeight,List.length_append,List.length_cons,List.zipIdx_append,
    Nat.zero_add,List.foldl_append,List.zipIdx_cons,List.foldl_cons]
  exact line

noncomputable def liveInstanceAffine (n : Nat) : CoordinateAffine (fun y ↦ liveWeight y n) where
  polynomial before after :=
    C (liveWeight (before++0::after) n) + X * C (liveWeight (before++1::after) n-liveWeight (before++0::after) n)
  eval before after x := by simpa using (live_instance_line before after n x).symm
  degree before after := (natDegree_add_le _ _).trans (max_le (by simp)
    (natDegree_mul_le.trans (by simp)))

noncomputable def tileInstanceAffine (s : Standalone.Layout) (a z src : List E) (t : Tile) :
    CoordinateAffine (fun y ↦ t.weight s ⟨a,y,z⟩ src) := by
  let b := t.instanceBits.toNat
  let n := (s.statement.counts.getD t.component.toNat 0).toNat
  let first := (n >>> (b+1)) <<< (b+1)
  let split := (CoordinateAffine.eqEval (src.take b)).concat (affineIndex (first >>> b)) b
  let j := t.localBits.toNat
  let scalar := eqIndex z t.component.toNat * suffix a j t.localOffset.toNat *
    suffix src (j+b) t.sourceOffset.toNat * eqEval (a.take j) ((src.drop b).take j)
  refine (split.scale scalar).congr ?_
  intro p
  simp only [Tile.weight,suffix,scalar,first,n,j,b]
  rw [eqEval_comm (src.take _) _]
  ring

noncomputable def readInstanceAffine (s : Standalone.Layout) (w : Nat → UInt64) (a z : List E) :
    CoordinateAffine (fun y ↦ ordinaryRead s w ⟨a,y,z⟩) := by
  have initial (v : View) (src : List E) : CoordinateAffine (fun y ↦ s.initial v ⟨a,y,z⟩ src) :=
    CoordinateAffine.listSum _ _ (tileInstanceAffine s a z src)
  refine CoordinateAffine.finSum _ _ fun i ↦ ?_
  let u := booleanPoint (s.header.wordBits.toNat+6) i
  refine ((((initial .word (u.drop 6)).scale (indexMle (u.take 6))).add
    (initial .bit u)).scale (bitEmbedding (denseBit w i))).congr ?_
  exact fun _ ↦ mul_comm _ _

noncomputable def supportInstanceAffine (s : Standalone.Layout) (z : List E) :
    CoordinateAffine (fun y ↦ s.support y z) :=
  CoordinateAffine.listSum _ _ fun (n,c) ↦ (liveInstanceAffine n.toNat).scale (eqIndex z c)

noncomputable def channelInstanceAffine (s : Standalone.Layout) (w : Nat → UInt64)
    (g : GateResult) (channel : Fin 8) :
    CoordinateAffine (fun y ↦ channelValue s w {g with instances := y} channel) := by
  let entries := s.key.allEntries
  let term := fun (e : Entry) y ↦ if e.channel = channel then
    rowCoefficient s.key g e * entryRead s w {g with instances := y} e else 0
  have each (e : Entry) : CoordinateAffine (term e) := by
    by_cases use : e.channel = channel
    · let z := booleanPoint s.key.componentBits e.component
      simp only [term,use,ite_true]
      apply CoordinateAffine.scale
      unfold entryRead
      cases h : e.column with
      | none => exact supportInstanceAffine s z
      | some j => exact readInstanceAffine s w (booleanPoint s.key.inputBits j) z
    · simpa only [term,use,ite_false] using CoordinateAffine.const 0
  refine (CoordinateAffine.listSum entries term each).congr ?_
  intro y
  simp only [channelValue,term,entries,sumE,← List.sum_eq_foldl,rowCoefficient]

end RCSModel.Soundness.MatrixAction
end
