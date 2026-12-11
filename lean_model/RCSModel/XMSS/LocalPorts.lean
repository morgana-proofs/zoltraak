module

public import RCSModel.XMSS.LeafOrigins

/-! Recover all the ports of one actual visit when one of its sends has been
identified. Each resulting receipt retains the visit identity needed to apply
a uniqueness statement on a different port. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

structure LocalSend {source : CheckedProgram} {trace : Trace source.toConcrete.toAbstract}
    (o : SendOccurrence trace) (cmp : R1cs) (slot : Fin cmp.sends.size) where
  ports : Ports (Message source.data.config.bus_words) cmp.sends.size cmp.receives.size
  valid : (cmp.toConcrete source.data.config.bus_words).toAbstract.relation ports
  sent : ports.send slot = o.message
  receipt : Fin cmp.receives.size → ReceiveOccurrence trace
  message : ∀ i, (receipt i).message = ports.receive i
  visit : ∀ i, (receipt i).visit = o.visit

theorem actualLocalSend {source : CheckedProgram} {trace : Trace source.toConcrete.toAbstract}
    {statement} (valid : Satisfies source.toConcrete.toAbstract statement trace)
    (o : SendOccurrence trace) (c : R1cs) (slot : Fin c.sends.size)
    (identity : source.data.components[o.1.val]? = some (.r1cs c)) (index : o.2.2.val=slot.val) :
    Nonempty (LocalSend o c slot) := by
  rcases o with ⟨id,visit,real⟩
  have eqn := abstract_component_eq source id c identity
  let p := AbstractPermCS.Component.castPorts eqn (trace.ports id visit)
  let input := fun i : Fin c.receives.size => Fin.cast (congrArg AbstractPermCS.Component.n_receive eqn).symm i
  let rcv := fun i : Fin c.receives.size => (⟨id,visit,input i⟩ : ReceiveOccurrence trace)
  have same : Fin.cast (congrArg AbstractPermCS.Component.n_send eqn) real = slot := Fin.ext index
  refine ⟨⟨p,AbstractPermCS.Component.castPorts_relation eqn _ (valid.1 id visit),?_,rcv,?_,fun _ => rfl⟩⟩
  · rw [← same]
    exact AbstractPermCS.Component.castPorts_send eqn (trace.ports id visit) real
  · intro i
    rfl

theorem sameSend_of_receipts {source : CheckedProgram} {trace : Trace source.toConcrete.toAbstract}
    {a b : SendOccurrence trace} {c : R1cs} {k : Fin c.sends.size}
    (pa : LocalSend a c k) (pb : LocalSend b c k) (r : Fin c.receives.size)
    (slots : a.2.2.val=b.2.2.val) (same : pa.receipt r=pb.receipt r) : a=b := by
  have visits := (pa.visit r).symm.trans ((congrArg ReceiveOccurrence.visit same).trans (pb.visit r))
  rcases a with ⟨id,i,p⟩
  rcases b with ⟨id',j,q⟩
  change (⟨id,i⟩ : Sigma fun c => Fin (trace.n_cmp_inst c)) = ⟨id',j⟩ at visits
  cases visits
  have ports : p=q := Fin.ext slots
  cases ports
  rfl

end RCSModel.XMSS.Production
end
