module

public import RCSModel.XMSS.LocalPorts
public import RCSModel.XMSS.ChainReceipts

/-! Keep the identity of an actual formatter, full sponge or terminal while
reading both its ordinary call receipt and its state receipt. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

structure RealVisit {source : CheckedProgram} (trace : Trace source.toConcrete.toAbstract) (cmp : R1cs) where
  component : Fin source.toConcrete.n_components
  instanceId : Fin (trace.n_cmp_inst component)
  identity : source.toConcrete.toAbstract component = (cmp.toConcrete source.data.config.bus_words).toAbstract

variable {source : CheckedProgram} {tr : Trace source.toConcrete.toAbstract} {c : R1cs}

def RealVisit.ports (v : RealVisit tr c) :=
  AbstractPermCS.Component.castPorts v.identity (tr.ports v.component v.instanceId)

def RealVisit.receive (v : RealVisit tr c) (s : Fin c.receives.size) : ReceiveOccurrence tr :=
  ⟨v.component,v.instanceId,Fin.cast (congrArg AbstractPermCS.Component.n_receive v.identity).symm s⟩

theorem RealVisit.message (v : RealVisit tr c) (s : Fin c.receives.size) : (v.receive s).message = v.ports.receive s := rfl

theorem RealVisit.sent (v : RealVisit tr c) (s : Fin c.sends.size) : TraceSent tr (v.ports.send s) :=
  ⟨v.component,v.instanceId,Fin.cast (congrArg AbstractPermCS.Component.n_send v.identity).symm s,rfl⟩

theorem RealVisit.valid (v : RealVisit tr c) {statement} (valid : Satisfies source.toConcrete.toAbstract statement tr) :
    (c.toConcrete source.data.config.bus_words).toAbstract.relation v.ports :=
  AbstractPermCS.Component.castPorts_relation v.identity _ (valid.1 v.component v.instanceId)

theorem RealVisit.eq_by_input (a b : RealVisit tr c) (s : Fin c.receives.size) (same : a.receive s=b.receive s) : a=b := by
  have visits := congrArg ReceiveOccurrence.visit same
  rcases a with ⟨i,j,h⟩
  rcases b with ⟨i',j',h'⟩
  change (⟨i,j⟩ : Sigma fun id => Fin (tr.n_cmp_inst id)) = ⟨i',j'⟩ at visits
  cases visits
  rfl

theorem realVisit_of_receipt (o : ReceiveOccurrence tr) (c : R1cs) (s : Fin c.receives.size)
    (identity : source.data.components[o.1.val]? = some (.r1cs c)) (slot : o.2.2.val=s.val) :
    ∃ v : RealVisit tr c, v.receive s=o := by
  rcases o with ⟨i,j,k⟩
  let v : RealVisit tr c := ⟨i,j,abstract_component_eq source i c identity⟩
  refine ⟨v,?_⟩
  exact ReceiveOccurrence.eq_of_visit_port (v.receive s) ⟨i,j,k⟩ rfl slot.symm

theorem reachedVisit {statement} (valid : Satisfies source.toConcrete.toAbstract statement tr)
    (empty : statement.publicReceive=0) (w : 2 ≤ source.data.config.bus_words) (id : Nat)
    (callee : ProgramCallPolicy source id.toUInt64 [(id,0)]) (c : R1cs)
    (shape : source.data.components[id]? = some (.r1cs c)) (first : 0<c.receives.size)
    (m : Message source.data.config.bus_words) (sent : TraceSent tr m)
    (tag : m ⟨0,by omega⟩=0) (key : m ⟨1,by omega⟩=id.toUInt64) :
    ∃ v : RealVisit tr c, v.ports.receive ⟨0,first⟩=m := by
  obtain ⟨sender,visit,out,msg⟩ := sent
  obtain ⟨i,j,k,matched⟩ := receive_of_send tr valid empty sender visit out
  rw [msg] at matched
  have location := callee.allowed w i (tr.ports i j) (valid.1 i j) k
    ((congrFun matched _).trans tag) ((congrFun matched _).trans key)
  simp only [List.mem_singleton,Prod.mk.injEq] at location
  let o : ReceiveOccurrence tr := ⟨i,j,k⟩
  obtain ⟨v,same⟩ := realVisit_of_receipt o c ⟨0,first⟩ (by change source.data.components[i.val]?= _; rw [location.1]; exact shape) location.2
  exact ⟨v,(v.message ⟨0,first⟩).symm.trans ((congrArg ReceiveOccurrence.message same).trans matched)⟩

structure LeafReceipts (source : CheckedProgram) where
  format : ∀ k : Fin 4, ProgramCallPolicy source (13+k.val).toUInt64 [(13+k.val,0)]
  sponge : ProgramCallPolicy source 18 [(18,0)]
  state : ProgramReceiverPolicy source 8386112019808603480 [(10,1),(18,1)]

def checkLeafReceipts (program : CheckedProgram) : Except String (LeafReceipts program) := do
  let checks (k : Fin 4) := checkProgramCalls program (13+k.val).toUInt64 [(13+k.val,0)]
  if ok : ∀ k, (checks k).isOk then
    return ⟨fun k => (checks k).toOption.get (by
      have passed := ok k
      cases result : checks k <;> simp_all [Except.isOk,Except.toBool,Except.toOption]),
      ← checkProgramCalls program 18 [(18,0)], ← checkProgramReceivers program 8386112019808603480 [(10,1),(18,1)]⟩
  else throw "WOTS leaf formatter receipt changed"

end RCSModel.XMSS.Production
end
