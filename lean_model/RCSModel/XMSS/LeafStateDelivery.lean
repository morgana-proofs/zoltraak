module

public import RCSModel.XMSS.FullSpongeUniqueness
public import RCSModel.XMSS.LeafVisits

/-! Identify the tagged state receipt on the scheduled visit. Equality of
the ordinary-call token suffices even when the 25 state words are arbitrary. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

abbrev leafStateTag : UInt64 := 8386112019808603480

theorem LeafExecution.state_delivery {source : CheckedProgram} (r : LeafExecution source) (receipts : LeafReceipts source)
    (m : Message source.data.config.bus_words) (sent : TraceSent r.trace m)
    (tag : m ⟨0,by have := r.width; omega⟩=leafStateTag) :
    (∃ v : RealVisit r.trace wotsDone, v.ports.receive (1 : Fin 2)=m) ∨
    (∃ v : RealVisit r.trace spongeFull, v.ports.receive (1 : Fin 2)=m) := by
  have width := r.width
  obtain ⟨sender,visit,slot,msg⟩ := sent
  obtain ⟨i,j,k,matched⟩ := receive_of_send r.trace r.valid rfl sender visit slot
  rw [msg] at matched
  have loc := receipts.state.allowed (by omega) i (r.trace.ports i j) (r.valid.1 i j) k
    ((congrFun matched _).trans tag)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at loc
  let o : ReceiveOccurrence r.trace := ⟨i,j,k⟩
  rcases loc with ⟨id,port⟩ | ⟨id,port⟩
  · obtain ⟨v,same⟩ := realVisit_of_receipt o wotsDone (1 : Fin 2)
      (by change source.data.components[i.val]?= _; rw [id]; exact r.cert.wotsTerminal.identity) port
    exact .inl ⟨v,(v.message (1 : Fin 2)).symm.trans ((congrArg ReceiveOccurrence.message same).trans matched)⟩
  · obtain ⟨v,same⟩ := realVisit_of_receipt o spongeFull (1 : Fin 2)
      (by change source.data.components[i.val]?= _; rw [id]; exact r.cert.sponges.full) port
    exact .inr ⟨v,(v.message (1 : Fin 2)).symm.trans ((congrArg ReceiveOccurrence.message same).trans matched)⟩

private theorem receiveLink (c : R1cs) (p : Ports (Message bus) c.sends.size c.receives.size)
    (valid : (c.toConcrete bus).toAbstract.relation p) (i j : Fin c.receives.size) (a b : Fin bus)
    (wire : c.receives[i.val].getD a.val (.constant 0) = c.receives[j.val].getD b.val (.constant 0)) :
    p.receive i a = p.receive j b := by
  obtain ⟨frame,_,read⟩ := port_bindings c p valid
  apply word_to_F128_injective
  rw [read,read,wire]

theorem LeafExecution.sponge_state {source : CheckedProgram} (r : LeafExecution source) (receipts : LeafReceipts source)
    (v : RealVisit r.trace spongeFull) (m : Message source.data.config.bus_words) (sent : TraceSent r.trace m)
    (tag : m ⟨0,by have := r.width; omega⟩=leafStateTag) (key : m ⟨1,by have := r.width; omega⟩=18)
    (token : m ⟨2,by have := r.width; omega⟩=v.ports.receive (0 : Fin 2) ⟨3,by have := r.width; omega⟩) :
    v.ports.receive (1 : Fin 2)=m := by
  have width := r.width
  rcases r.state_delivery receipts m sent tag with ⟨other,received⟩ | ⟨other,received⟩
  · have fixed := received_constant wotsDone other.ports (other.valid r.valid) (1 : Fin 2) ⟨1,by omega⟩ 10 rfl
    exact False.elim (by have := fixed.symm.trans ((congrFun received _).trans key); contradiction)
  · have linked := receiveLink spongeFull other.ports (other.valid r.valid) (0 : Fin 2) (1 : Fin 2)
      ⟨3,by omega⟩ ⟨2,by omega⟩ rfl
    have ordinary (w : RealVisit r.trace spongeFull) :
        leafCallAt (by omega) 18 ⟨3,by omega⟩ (w.ports.receive (0 : Fin 2) ⟨3,by omega⟩).toNat (w.receive (0 : Fin 2)).message :=
      ⟨received_constant spongeFull w.ports (w.valid r.valid) (0 : Fin 2) _ 0 rfl,
        received_constant spongeFull w.ports (w.valid r.valid) (0 : Fin 2) _ 18 rfl,rfl⟩
    have sameToken := linked.trans ((congrFun received _).trans token)
    have incoming := ordinary other
    rw [sameToken] at incoming
    have eqn := RealVisit.eq_by_input other v (0 : Fin 2)
      (r.sponge_unique _ _ _ incoming (ordinary v))
    exact eqn ▸ received

theorem LeafExecution.terminal_state {source : CheckedProgram} (r : LeafExecution source) (receipts : LeafReceipts source)
    (v : RealVisit r.trace wotsDone) (m : Message source.data.config.bus_words) (sent : TraceSent r.trace m)
    (tag : m ⟨0,by have := r.width; omega⟩=leafStateTag) (key : m ⟨1,by have := r.width; omega⟩=10)
    (token : m ⟨2,by have := r.width; omega⟩=v.ports.receive (0 : Fin 2) ⟨2,by have := r.width; omega⟩) :
    v.ports.receive (1 : Fin 2)=m := by
  have width := r.width
  rcases r.state_delivery receipts m sent tag with ⟨other,received⟩ | ⟨other,received⟩
  · have linked := receiveLink wotsDone other.ports (other.valid r.valid) (0 : Fin 2) (1 : Fin 2)
      ⟨2,by omega⟩ ⟨2,by omega⟩ rfl
    have ordinary (w : RealVisit r.trace wotsDone) :
        r.call 10 (w.ports.receive (0 : Fin 2) ⟨2,by omega⟩).toNat (w.receive (0 : Fin 2)).message :=
      ⟨received_constant wotsDone w.ports (w.valid r.valid) (0 : Fin 2) _ 0 rfl,
        received_constant wotsDone w.ports (w.valid r.valid) (0 : Fin 2) _ 10 rfl,rfl⟩
    have sameToken := linked.trans ((congrFun received _).trans token)
    have incoming := ordinary other
    rw [sameToken] at incoming
    have eqn := RealVisit.eq_by_input other v (0 : Fin 2)
      (r.terminal_unique _ _ _ incoming (ordinary v))
    exact eqn ▸ received
  · have fixed := received_constant spongeFull other.ports (other.valid r.valid) (1 : Fin 2) ⟨1,by omega⟩ 18 rfl
    exact False.elim (by have := fixed.symm.trans ((congrFun received _).trans key); contradiction)

end RCSModel.XMSS.Production
end
