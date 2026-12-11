module

public import RCSModel.Recursive.ComponentsIntakeBuses
public import RCSModel.Recursive.ComponentsIntakeRules
public import RCSModel.Recursive.ComponentsEvents

/-! Recover real row-step or terminal visits from the child WALK bus. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

inductive IntakeEvent {source : CheckedProgram} (checked : CertifiedIntake source)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (message : Message source.data.config.bus_words) : Prop where
  | terminal (ports : AbstractPermCS.Ports (Message source.data.config.bus_words)
        checked.start.component.sends.size checked.start.component.receives.size)
      (valid : (checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation ports)
      (received : ports.receive checked.last.slot = message)
      (input : TraceReceived trace (ports.receive checked.input.slot)) : IntakeEvent checked trace message
  | row (ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 2)
      (valid : (intakeRow.toConcrete source.data.config.bus_words).toAbstract.relation ports)
      (received : ports.receive 0 = message)
      (next : TraceSent trace (ports.send 1)) (output : TraceSent trace (ports.send 0))
      (rom : TraceReceived trace (ports.receive 1)) :
      IntakeEvent checked trace message

theorem intake_event {source : CheckedProgram} (checked : CertifiedIntake source)
    (buses : CertifiedIntakeBuses source) (width : 1 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (noPublicReceive : statement.publicReceive = 0) (message : Message source.data.config.bus_words)
    (sent : TraceSent trace message) (tagged : message ⟨0,by omega⟩ = rowsTag.toUInt64) :
    IntakeEvent checked trace message := by
  obtain ⟨sender,step,output,sent⟩ := sent
  obtain ⟨id,visit,input,matched⟩ := receive_of_send trace valid noPublicReceive sender step output
  rw [sent] at matched
  have allowed := buses.rowsReceive.allowed width id (trace.ports id visit) (valid.1 id visit) input
    ((congrFun matched _).trans tagged)
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,Prod.mk.injEq] at allowed
  rcases allowed with ⟨start,index⟩ | ⟨row,index⟩
  · have raw : source.data.components[id.val]? = some (.r1cs checked.start.component) := by
      simpa only [start] using checked.start.identity
    have identity : source.toConcrete.toAbstract id =
        (checked.start.component.toConcrete source.data.config.bus_words).toAbstract := by
      unfold Program.toAbstract
      rw [source.component_eq id checked.start.component raw]
    let ports := AbstractPermCS.Component.castPorts identity (trace.ports id visit)
    have localValid := AbstractPermCS.Component.castPorts_relation identity (trace.ports id visit) (valid.1 id visit)
    have last : Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) input = checked.last.slot :=
      Fin.ext (index.trans checked.lastIndex.symm)
    have preserved := AbstractPermCS.Component.castPorts_receive identity (trace.ports id visit) input
    rw [last] at preserved
    exact .terminal ports localValid (preserved.trans matched)
      ⟨id,visit,Fin.cast (congrArg AbstractPermCS.Component.n_receive identity).symm checked.input.slot,rfl⟩
  · have raw : source.data.components[id.val]? = some (.r1cs intakeRow) := by
      simpa only [row] using checked.row
    have identity : source.toConcrete.toAbstract id =
        (intakeRow.toConcrete source.data.config.bus_words).toAbstract := by
      unfold Program.toAbstract
      rw [source.component_eq id intakeRow raw]
    let ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 2 :=
      AbstractPermCS.Component.castPorts identity (trace.ports id visit)
    have localValid := AbstractPermCS.Component.castPorts_relation identity (trace.ports id visit) (valid.1 id visit)
    have first : Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) input = (0 : Fin 2) := Fin.ext index
    have preserved := AbstractPermCS.Component.castPorts_receive identity (trace.ports id visit) input
    rw [first] at preserved
    exact .row ports localValid (preserved.trans matched)
      ⟨id,visit,Fin.cast (congrArg AbstractPermCS.Component.n_send identity).symm (1 : Fin 2),rfl⟩
      ⟨id,visit,Fin.cast (congrArg AbstractPermCS.Component.n_send identity).symm (0 : Fin 2),rfl⟩
      ⟨id,visit,Fin.cast (congrArg AbstractPermCS.Component.n_receive identity).symm (1 : Fin 2),rfl⟩

end RCSModel.Recursive.Components
