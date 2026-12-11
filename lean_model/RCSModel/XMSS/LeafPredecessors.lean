module

public import RCSModel.XMSS.LeafIntake
public import RCSModel.XMSS.WotsMessageHeader

/-! Identify the unique possible previous token from an actual WOTS call.
An entry starts at a multiple of 32. A block whose successor is another
block increments its old token without crossing a multiple of eight. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

abbrev LeafExecution.call {source : CheckedProgram} (r : LeafExecution source) (callee : UInt64)
    (token : Nat) : Message source.data.config.bus_words → Prop := leafCallAt (bus := source.data.config.bus_words) (by have := r.width; omega) callee ⟨2,by have := r.width; omega⟩ token

structure InputOf {source : CheckedProgram} {r : LeafExecution source} (o : SendOccurrence r.trace)
    (slot : Nat) (callee : UInt64) (token : Nat) where
  input : ReceiveOccurrence r.trace
  visit : input.visit = o.visit
  slotNumber : o.2.2.val = slot
  received : r.call callee token input.message

theorem InputOf.same {source : CheckedProgram} {r : LeafExecution source}
    {x y : SendOccurrence r.trace} {slot callee token}
    (px : InputOf x slot callee token) (py : InputOf y slot callee token) (same : px.input=py.input) : x=y := by
  have visits := px.visit.symm.trans ((congrArg ReceiveOccurrence.visit same).trans py.visit)
  rcases x with ⟨id,i,p⟩
  rcases y with ⟨id',j,q⟩
  change (⟨id,i⟩ : Sigma fun c => Fin (r.trace.n_cmp_inst c)) = ⟨id',j⟩ at visits
  cases visits
  have eqn : p=q := Fin.ext (px.slotNumber.trans py.slotNumber.symm)
  cases eqn
  rfl

theorem LeafExecution.initial_origin {source : CheckedProgram} (r : LeafExecution source)
    (o : SendOccurrence r.trace) (id : o.1.val=8) (slot : o.2.2.val=1) (u : Nat)
    (token : (o.message ⟨2,by have := r.width; omega⟩).toNat=u) :
    u%8=0 ∧ Nonempty (InputOf (r := r) o 1 8 (u/32)) := by
  have width := r.width
  obtain ⟨p⟩ := actualLocalSend r.valid o wotsEntry (1 : Fin 2) (by simpa only [id] using r.cert.wotsEntry.identity) slot
  let incoming := p.receipt (0 : Fin 1)
  have same (j : Fin source.data.config.bus_words) := congrFun (p.message (0 : Fin 1)) j
  have step := wotsEntry_stateToken (by omega) p.ports p.valid
  have out := (congrArg UInt64.toNat (congrFun p.sent ⟨2,by omega⟩)).trans token
  have tag := received_constant wotsEntry p.ports p.valid (0 : Fin 1) ⟨0,by omega⟩ 0 rfl
  have key := received_constant wotsEntry p.ports p.valid (0 : Fin 1) ⟨1,by omega⟩ 8 rfl
  refine ⟨by omega,⟨⟨incoming,p.visit (0 : Fin 1),slot,(same _).trans tag,(same _).trans key,?_⟩⟩⟩
  rw [same]
  omega

theorem LeafExecution.block_origin {source : CheckedProgram} (r : LeafExecution source)
    (o : SendOccurrence r.trace) (id : o.1.val=9) (slot : o.2.2.val=10) (u : Nat) (callee : UInt64)
    (key : o.message ⟨1,by have := r.width; omega⟩=callee)
    (token : (o.message ⟨2,by have := r.width; omega⟩).toNat=u) :
    0<u ∧ (callee=9 → u%8≠0) ∧ Nonempty (InputOf (r := r) o 10 9 (u-1)) := by
  have width := r.width
  let l := r.cert.lookups
  obtain ⟨p⟩ := actualLocalSend r.valid o l.decoder.source.component ⟨10,by rw [l.sends]; decide⟩
    (by simpa only [id] using l.decoder.source.identity) slot
  let input : Fin l.decoder.source.component.receives.size := ⟨0,by rw [l.receipt]; decide⟩
  have same (j : Fin source.data.config.bus_words) := congrFun (p.message input) j
  obtain ⟨a,d,rule⟩ := wotsBlock_sound l r.cert.routing r.cert.direct (by omega) p.ports p.valid
  have next : (wotsInput l p.ports ⟨2,by omega⟩).toNat+1=u :=
    rule.nextToken.symm.trans ((congrArg UInt64.toNat (congrFun p.sent _)).trans token)
  have index := rule.tokenIndex
  refine ⟨by omega,?_,?_⟩
  · intro nine
    have active : successorTable a=9 := rule.targets.2.1.symm.trans ((congrFun p.sent _).trans (key.trans nine))
    have nonfinal : a.val≠7 := by
      intro final
      simp [successorTable,final] at active
    have bounded := a.isLt
    omega
  · have tag := received_constant l.decoder.source.component p.ports p.valid input ⟨0,by omega⟩ 0
      (by simp [input,l.receipt,wotsBlockReceipt,Array.getD])
    have key := received_constant l.decoder.source.component p.ports p.valid input ⟨1,by omega⟩ 9
      (by simp [input,l.receipt,wotsBlockReceipt,Array.getD])
    refine ⟨⟨p.receipt input,p.visit input,slot,(same _).trans tag,(same _).trans key,?_⟩⟩
    rw [same]
    change (wotsInput l p.ports ⟨2,by omega⟩).toNat=u-1
    omega

end RCSModel.XMSS.Production
end
