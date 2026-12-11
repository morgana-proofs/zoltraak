module

public import RCSModel.Soundness.InstanceRounds

/-! Multilinearity of one real sparse channel in the concatenation of high
instance, component and row coordinates. An instance prefix fixes an RMFE
lane, and a slot prefix fixes a child of the last product-tree node. -/
@[expose] public section
namespace RCSModel.Soundness.ScheduledChannels

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator
open RCSModel.Accumulator.TensorSemantics RCSModel.Soundness.MatrixAction
open GateTail BusSlot Opening Tiling

/-- Each disjoint coordinate block occurs in a separate multilinear factor. -/
def frame (s : Standalone.Layout) (highBits : Nat) (lane slotPrefix gamma p : List E) : GateResult :=
  let row := (p.drop highBits).drop s.key.componentBits
  ⟨0,lane ++ p.take highBits,(p.drop highBits).take s.key.componentBits,
    ⟨row,row,slotPrefix++row,gamma,[]⟩,[]⟩

noncomputable def withPrefix {f : List E → E} (a : CoordinateAffine f) (fixed : List E) :
    CoordinateAffine (fun t ↦ f (fixed++t)) where
  polynomial before after := a.polynomial (fixed++before) after
  eval before after x := by rw [a.eval,List.append_assoc]
  degree before after := a.degree (fixed++before) after

noncomputable def readAlong (s : Standalone.Layout) (w : Nat → UInt64) (e : Entry) :
    CoordinateAffine (fun y ↦ e.column.elim (s.support y (booleanPoint s.key.componentBits e.component))
      (fun j ↦ ordinaryRead s w ⟨booleanPoint s.key.inputBits j,y,booleanPoint s.key.componentBits e.component⟩)) := by
  cases col : e.column with
  | none => exact supportInstanceAffine s _
  | some j => exact readInstanceAffine s w _ _

def rowFactor (s : Standalone.Layout) (e : Entry) (slotPrefix gamma row : List E) : E :=
  if e.channel.val < 3 then (eqKernel row).getD e.row 0
  else if e.channel.val < 6 then (eqKernel row).getD e.row 0
  else gamma.getD (e.row % 2^(log2Ceil s.key.tupleWords)) 0 *
    (eqKernel (slotPrefix++row)).getD (e.row / 2^(log2Ceil s.key.tupleWords)) 0

noncomputable def rowAffine (s : Standalone.Layout) (e : Entry) (slotPrefix gamma : List E) :
    CoordinateAffine (rowFactor s e slotPrefix gamma) := by
  unfold rowFactor
  split
  · exact CoordinateAffine.kernelAt _
  · split
    · exact CoordinateAffine.kernelAt _
    · exact (withPrefix (CoordinateAffine.kernelAt _) _).scale _

noncomputable def channel (s : Standalone.Layout) (w : Nat → UInt64) (highBits : Nat)
    (lane slotPrefix gamma : List E) (ch : Fin 8) :
    CoordinateAffine (fun p ↦ channelValue s w (frame s highBits lane slotPrefix gamma p) ch) := by
  let G := frame s highBits lane slotPrefix gamma
  let term := fun (e : Entry) p ↦ if e.channel=ch then rowCoefficient s.key (G p) e * entryRead s w (G p) e else 0
  have affine (e : Entry) : CoordinateAffine (term e) := by
    by_cases active : e.channel=ch
    · let row := rowAffine s e slotPrefix gamma
      let component := CoordinateAffine.kernelAt e.component
      let inst := withPrefix (readAlong s w e) lane
      refine ((inst.concat (component.concat row s.key.componentBits) highBits).scale e.coefficient).congr ?_
      intro p
      simp only [term,G,active,ite_true,frame,rowCoefficient,entryRead,rowFactor]
      ring
    · simpa only [term,active,ite_false] using CoordinateAffine.const 0
  refine (CoordinateAffine.listSum s.key.allEntries term affine).congr ?_
  intro p
  simp only [channelValue,sumE,← List.sum_eq_foldl,term,G]

noncomputable def active (s : Standalone.Layout) (highBits : Nat) (lane slotPrefix gamma : List E)
    (side : Bool) : CoordinateAffine (fun p ↦ let g := frame s highBits lane slotPrefix gamma p
      s.activeSlots g.operands.slot g.instances g.components side) := by
  unfold Standalone.Layout.activeSlots
  refine CoordinateAffine.listSum _ _ fun ((c,n),i) ↦ ?_
  let inst := withPrefix (liveInstanceAffine n.toNat) lane
  let slot := withPrefix (liveInstanceAffine (if side then c.receiveSlots else c.sendSlots)) slotPrefix
  refine (inst.concat ((affineIndex i).concat slot s.key.componentBits) highBits).congr ?_
  intro p
  dsimp only [frame]
  ring

noncomputable def child (s : Standalone.Layout) (w : Nat → UInt64) (highBits : Nat)
    (lane gamma : List E) (beta : E) (side : Bool) (b : E) :
    CoordinateAffine (fun p ↦ factor s w beta (frame s highBits lane [] gamma p) side b) :=
  (channel s w highBits lane [b] gamma (portIndex side)).add
    ((CoordinateAffine.const 1).add ((active s highBits lane [b] gamma side).scale (1+beta)))

end RCSModel.Soundness.ScheduledChannels
end
