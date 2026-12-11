module

public import RCSModel.Recursive.ComponentsInitialRows
public import RCSModel.Recursive.ComponentsFirstMessage

/-! Link a received child request to its actual first-WALK sender occurrence.
Uniqueness concerns visits, so nondeterministic child data cannot create a
second intake with the same ordinal and parent start address. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

structure IntakeOrigin {source dimension} (run : IntakeExecution source dimension)
    (ports : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size) where
  first : AbstractPermCS.SendOccurrence run.trace
  input : AbstractPermCS.ReceiveOccurrence run.trace
  sent : first.message = ports.send run.checked.first.slot
  received : input.message = ports.receive run.checked.input.slot
  sameVisit : input.visit = first.visit
  inputPort : input.2.2.val = 0

theorem intake_origin {source dimension} (run : IntakeExecution source dimension)
    (ports : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size)
    (localValid : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation ports)
    (actual : TraceReceived run.trace (ports.receive run.checked.input.slot)) : Nonempty (IntakeOrigin run ports) := by
  have width := run.width
  obtain ⟨id,visit,input,received⟩ := actual
  have shape : run.checked.start.component.receives[run.checked.input.slot].getD 0 (.constant 0) = .constant childInputTag :=
    congrArg (fun p : Array PortWord => p.getD 0 (.constant 0)) run.checked.input.shape
  have tag := received_constant run.checked.start.component ports localValid run.checked.input.slot ⟨0,by omega⟩ childInputTag shape
  have allowed := run.receivers.children.allowed (by omega) id (run.trace.ports id visit) (run.valid.1 id visit) input
    ((congrFun received _).trans tag)
  simp only [List.mem_singleton,Prod.mk.injEq] at allowed
  have raw : source.data.components[id.val]? = some (.r1cs run.checked.start.component) := by
    simpa only [allowed.1] using run.checked.start.identity
  have identity : source.toConcrete.toAbstract id =
      (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract := by
    unfold Program.toAbstract
    rw [source.component_eq id run.checked.start.component raw]
  let realPorts := AbstractPermCS.Component.castPorts identity (run.trace.ports id visit)
  have realValid := AbstractPermCS.Component.castPorts_relation identity (run.trace.ports id visit) (run.valid.1 id visit)
  have firstInput : Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) input = run.checked.input.slot :=
    Fin.ext (allowed.2.trans run.checked.inputIndex.symm)
  have preserved := AbstractPermCS.Component.castPorts_receive identity (run.trace.ports id visit) input
  rw [firstInput] at preserved
  have sameInput : realPorts.receive run.checked.input.slot = ports.receive run.checked.input.slot := preserved.trans received
  have sameFirst : realPorts.send run.checked.first.slot = ports.send run.checked.first.slot := by
    rw [intake_first_message run.checked (by omega) realPorts realValid,
      intake_first_message run.checked (by omega) ports localValid,sameInput]
  let output := Fin.cast (congrArg AbstractPermCS.Component.n_send identity).symm run.checked.first.slot
  let first : AbstractPermCS.SendOccurrence run.trace := ⟨id,visit,output⟩
  have sent : first.message = ports.send run.checked.first.slot :=
    (AbstractPermCS.Component.castPorts_send identity (run.trace.ports id visit) output).symm.trans sameFirst
  exact ⟨⟨first,⟨id,visit,input⟩,sent,received,rfl,allowed.2⟩⟩

/-- Two intakes with the same child ordinal and initial parent address are
the same actual request. This follows from ROM multiplicity, including for
unrooted visits; uniqueness is not an additional protocol assumption. -/
theorem intake_inputs_unique {source dimension} (run : IntakeExecution source dimension)
    (a b : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size)
    (ha : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation a)
    (hb : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation b)
    (actualA : TraceReceived run.trace (a.receive run.checked.input.slot))
    (actualB : TraceReceived run.trace (b.receive run.checked.input.slot))
    (ordinal : a.receive run.checked.input.slot ⟨3,by have := run.width; omega⟩ =
      b.receive run.checked.input.slot ⟨3,by have := run.width; omega⟩)
    (start : a.receive run.checked.input.slot ⟨1,by have := run.width; omega⟩ =
      b.receive run.checked.input.slot ⟨1,by have := run.width; omega⟩) :
    a.receive run.checked.input.slot = b.receive run.checked.input.slot := by
  have width := run.width
  obtain ⟨pa⟩ := intake_origin run a ha actualA
  obtain ⟨pb⟩ := intake_origin run b hb actualB
  have firstLayout := pa.sent.trans (intake_first_message run.checked (by omega) a ha)
  have tag : pa.first.message ⟨0,by omega⟩ = rowsTag.toUInt64 := congrFun firstLayout _
  have zero : pa.first.message ⟨2,by omega⟩ = 0 := congrFun firstLayout _
  have sameFirst : a.send run.checked.first.slot = b.send run.checked.first.slot := by
    rw [intake_first_message run.checked (by omega) a ha,intake_first_message run.checked (by omega) b hb,ordinal,start]
  have same := initial_send_unique run pa.first pb.first tag zero (pa.sent.trans (sameFirst.trans pb.sent.symm))
  have visits := pa.sameVisit.trans ((congrArg AbstractPermCS.SendOccurrence.visit same).trans pb.sameVisit.symm)
  have requests := AbstractPermCS.ReceiveOccurrence.eq_of_visit_port pa.input pb.input visits
    (pa.inputPort.trans pb.inputPort.symm)
  exact pa.received.symm.trans ((congrArg AbstractPermCS.ReceiveOccurrence.message requests).trans pb.received)

end RCSModel.Recursive.Components
