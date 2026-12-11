module

public import RCSModel.Recursive.ComponentsTrace
public import RCSModel.Recursive.ComponentsReceivers
public import RCSModel.Recursive.ComponentsCalls

/-! Recover typed partition visits from the actual balanced program trace. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def TraceSent {Msg : Type} {n : Nat} {program : AbstractPermCS.Program Msg n}
    (trace : AbstractPermCS.Trace program) (message : Msg) : Prop :=
  ∃ component visit port, (trace.ports component visit).send port = message

inductive CursorEvent {source : CheckedProgram} (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (input : Message source.data.config.bus_words) : Prop where
  | done (ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 0 1)
      (valid : (done.toConcrete source.data.config.bus_words).toAbstract.relation ports)
      (received : ports.receive 0 = input) : CursorEvent trace input
  | single (ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1)
      (valid : (single.toConcrete source.data.config.bus_words).toAbstract.relation ports)
      (received : ports.receive 0 = input)
      (cursor : TraceSent trace (ports.send 1)) (xmss : TraceSent trace (ports.send 0)) : CursorEvent trace input
  | child (ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1)
      (valid : (child.toConcrete source.data.config.bus_words).toAbstract.relation ports)
      (received : ports.receive 0 = input)
      (cursor : TraceSent trace (ports.send 0)) (proof : TraceSent trace (ports.send 1)) : CursorEvent trace input

theorem cursor_event {source : CheckedProgram} (descriptors : CertifiedPartition source)
    (receivers : CertifiedReceivers source) (width : 9 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (noPublicReceive : statement.publicReceive = 0) (input : Message source.data.config.bus_words)
    (sent : TraceSent trace input) (tag : input ⟨0,by omega⟩ = cursorTag.toUInt64) :
    CursorEvent trace input := by
  obtain ⟨sender,visit,output,sent⟩ := sent
  obtain ⟨id,step,slot,matched⟩ := receive_of_send trace valid noPublicReceive sender visit output
  rw [sent] at matched
  have kind := receivers.cursors.allowed (by omega) id (trace.ports id step)
    (valid.1 id step) slot ((congrFun matched ⟨0,by omega⟩).trans tag)
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at kind
  rcases kind with ⟨isSingle,_⟩ | ⟨isDone,_⟩ | ⟨isChild,_⟩
  · have raw : source.data.components[id.val]? = some (.r1cs single) := by
      simpa only [isSingle] using descriptors.single
    have identity : source.toConcrete.toAbstract id = (single.toConcrete source.data.config.bus_words).toAbstract := by
      unfold Program.toAbstract
      rw [source.component_eq id single raw]
    let ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1 :=
      AbstractPermCS.Component.castPorts identity (trace.ports id step)
    have localValid := AbstractPermCS.Component.castPorts_relation identity (trace.ports id step) (valid.1 id step)
    have received : ports.receive 0 = input := by
      have original := AbstractPermCS.Component.castPorts_receive identity (trace.ports id step) slot
      have zero : Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) slot = (0 : Fin 1) := Fin.eq_zero _
      rw [zero] at original
      exact original.trans matched
    apply CursorEvent.single ports localValid received
    · exact ⟨id,step,Fin.cast (congrArg AbstractPermCS.Component.n_send identity).symm (1 : Fin 2),rfl⟩
    · exact ⟨id,step,Fin.cast (congrArg AbstractPermCS.Component.n_send identity).symm (0 : Fin 2),rfl⟩
  · have raw : source.data.components[id.val]? = some (.r1cs done) := by
      simpa only [isDone] using descriptors.done
    have identity : source.toConcrete.toAbstract id = (done.toConcrete source.data.config.bus_words).toAbstract := by
      unfold Program.toAbstract
      rw [source.component_eq id done raw]
    let ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 0 1 :=
      AbstractPermCS.Component.castPorts identity (trace.ports id step)
    have localValid := AbstractPermCS.Component.castPorts_relation identity (trace.ports id step) (valid.1 id step)
    have received : ports.receive 0 = input := by
      have original := AbstractPermCS.Component.castPorts_receive identity (trace.ports id step) slot
      have zero : Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) slot = (0 : Fin 1) := Fin.eq_zero _
      rw [zero] at original
      exact original.trans matched
    exact CursorEvent.done ports localValid received
  · have raw : source.data.components[id.val]? = some (.r1cs child) := by
      simpa only [isChild] using descriptors.child
    have identity : source.toConcrete.toAbstract id = (child.toConcrete source.data.config.bus_words).toAbstract := by
      unfold Program.toAbstract
      rw [source.component_eq id child raw]
    let ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1 :=
      AbstractPermCS.Component.castPorts identity (trace.ports id step)
    have localValid := AbstractPermCS.Component.castPorts_relation identity (trace.ports id step) (valid.1 id step)
    have received : ports.receive 0 = input := by
      have original := AbstractPermCS.Component.castPorts_receive identity (trace.ports id step) slot
      have zero : Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) slot = (0 : Fin 1) := Fin.eq_zero _
      rw [zero] at original
      exact original.trans matched
    apply CursorEvent.child ports localValid received
    · exact ⟨id,step,Fin.cast (congrArg AbstractPermCS.Component.n_send identity).symm (0 : Fin 2),rfl⟩
    · exact ⟨id,step,Fin.cast (congrArg AbstractPermCS.Component.n_send identity).symm (1 : Fin 2),rfl⟩

end RCSModel.Recursive.Components
