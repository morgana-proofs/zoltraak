module

public import RCSModel.Recursive.ComponentsHeaderRelay
public import RCSModel.XMSS.ChainReceipts

/-! Each block on a finite HASH walk consumes 17 WORD receipts in cursor
order and applies a real Keccak-f permutation to that rate block. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production LeanVM.Semantics

private theorem same_receipts (r : R1cs) (p : AbstractPermCS.Ports (Message bus) r.sends.size r.receives.size)
    (valid : (r.toConcrete bus).toAbstract.relation p) (a b : Fin r.receives.size) (i j : Fin bus)
    (h : r.receives[a].getD i.val (.constant 0) = r.receives[b].getD j.val (.constant 0)) :
    p.receive a i = p.receive b j := by
  obtain ⟨f,_,recv⟩ := port_bindings r p valid
  exact word_to_F128_injective ((recv a i).trans ((congrArg (fun w ↦ evalWord w f) h).trans (recv b j).symm))

theorem header_block_cursors (width : 5 ≤ bus) (p : AbstractPermCS.Ports (Message bus) 2 18)
    (valid : (headerBlock.toConcrete bus).toAbstract.relation p) :
    p.send 1 ⟨1,by omega⟩ = p.receive 0 ⟨1,by omega⟩ ∧
    (∀ i : Fin 17, p.receive (blockWordSlot i) ⟨1,by omega⟩ = p.receive 0 ⟨1,by omega⟩) ∧
    p.receive (blockWordSlot 0) ⟨2,by omega⟩ = p.receive 0 ⟨3,by omega⟩ ∧
    (∀ i : Fin 16, p.receive (blockWordSlot i.castSucc) ⟨3,by omega⟩ =
      p.receive (blockWordSlot i.succ) ⟨2,by omega⟩) ∧
    p.send 1 ⟨3,by omega⟩ = p.receive (blockWordSlot 16) ⟨3,by omega⟩ := by
  constructor
  · apply sent_received_same headerBlock p valid (1 : Fin 2) (0 : Fin 18)
    simp [headerBlock,Array.getD_eq_getD_getElem?,Array.getElem?_append]
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    apply same_receipts headerBlock p valid (blockWordSlot i) (0 : Fin 18)
    change headerBlock.receives[(blockWordSlot i).val].getD 1 _ = headerBlock.receives[0].getD 1 _
    have old : headerBlock.receives[0].getD 1 (.constant 0) = .witness 1 := by decide
    rw [old]
    simp (disch := omega) [headerBlock,headerBlockWord,blockWordSlot,Array.getD,Array.getElem_append,
      Array.getElem_ofFn,show ¬1+i.val<1 by omega]
  · apply same_receipts headerBlock p valid (blockWordSlot 0) (0 : Fin 18)
    change headerBlock.receives[1].getD 2 (.constant 0) = headerBlock.receives[0].getD 3 (.constant 0)
    decide
  · intro i
    apply same_receipts headerBlock p valid (blockWordSlot i.castSucc) (blockWordSlot i.succ)
    simp (disch := omega) [headerBlock,headerBlockWord,blockWordSlot,Array.getD,Array.getElem_append,
      Array.getElem_ofFn,show ¬1+i.val<1 by omega,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · apply sent_received_same headerBlock p valid (1 : Fin 2) (blockWordSlot 16)
    simp [headerBlock,headerBlockWord,blockWordSlot,Array.getD_eq_getD_getElem?,Array.getElem?_append]

def HeaderTransition {source : CheckedProgram} (fits : 52 ≤ source.data.config.bus_words)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract) (a b : Message source.data.config.bus_words) : Prop :=
  ∃ (words : Fin 17 → Message source.data.config.bus_words) (last : Bool) (state : KeccakState),
    b ⟨1,by omega⟩ = a ⟨1,by omega⟩ ∧ b ⟨2,by omega⟩ = (if last then 1 else 0) ∧
    (∀ j, TraceReceived trace (words j) ∧ words j ⟨1,by omega⟩ = a ⟨1,by omega⟩) ∧
    words 0 ⟨2,by omega⟩ = a ⟨3,by omega⟩ ∧
    (∀ i : Fin 16, words i.castSucc ⟨3,by omega⟩ = words i.succ ⟨2,by omega⟩) ∧
    b ⟨3,by omega⟩ = words 16 ⟨3,by omega⟩ ∧
    (∀ i : Fin 25, state[i.val] = appliedLane (fun j ↦ a ⟨4+j.val,by omega⟩)
      (fun j ↦ words j ⟨4,by omega⟩) last i) ∧
    ∀ i : Fin 25, b ⟨4+i.val,by omega⟩ = if i.val < 4 ∨ last=false then (keccakF1600 state)[i.val] else 0

theorem header_transition_of_visit {source} (c : CertifiedHeaderBlock source)
    (sponges : CertifiedSponges source) (callees : ChainCallees source) (fits : 52 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace) (closed : statement.publicReceive=0)
    (v : Fin (trace.n_cmp_inst c.index)) :
    HeaderTransition fits trace ((trace.ports c.index v).receive c.inputPort) ((trace.ports c.index v).send c.outputPort) := by
  let p : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 18 :=
    AbstractPermCS.Component.castPorts c.component (trace.ports c.index v)
  have hp := AbstractPermCS.Component.castPorts_relation c.component _ (valid.1 c.index v)
  have sent (i : Fin 2) : TraceSent trace (p.send i) :=
    ⟨c.index,v,Fin.cast (congrArg AbstractPermCS.Component.n_send c.component).symm i,rfl⟩
  have recv (k : Fin 18) : TraceReceived trace (p.receive k) :=
    ⟨c.index,v,Fin.cast (congrArg AbstractPermCS.Component.n_receive c.component).symm k,rfl⟩
  have call := keccakCall_of_send sponges callees trace valid closed fits (p.send 0) (sent 0)
    (sent_constant headerBlock p hp (0 : Fin 2) _ 0 (by simp [headerBlock,Array.getD_eq_getD_getElem?,Array.getElem?_append]))
    (sent_constant headerBlock p hp (0 : Fin 2) _ 19 (by simp [headerBlock,Array.getD_eq_getD_getElem?,Array.getElem?_append]))
  obtain ⟨last,state,flag,absorb,digest⟩ := header_block_digest fits p hp call
  obtain ⟨child,ids,first,inner,finish⟩ := header_block_cursors (by omega) p hp
  change HeaderTransition fits trace (p.receive 0) (p.send 1)
  exact ⟨fun j ↦ p.receive (blockWordSlot j),last,state,child,flag,fun j ↦ ⟨recv _,ids j⟩,first,inner,finish,absorb,digest⟩

end RCSModel.Recursive.Components
