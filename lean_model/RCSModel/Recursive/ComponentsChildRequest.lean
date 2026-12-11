module

public import RCSModel.Recursive.ComponentsIntakeWalk
public import RCSModel.Recursive.ComponentsSignerROM

/-! Every consumed child-intake request originates at the actual proper-range
partition component, including requests outside the selected root walk. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

theorem child_request_source {source : CheckedProgram} (partition : CertifiedPartition source)
    (buses : CertifiedIntakeBuses source) (inputs : CertifiedMaskInputs source) (callers : CertifiedCallers source)
    (width : 9 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (noAxis : NoPublicCall (by omega) statement 79) (noCoordinate : NoPublicCall (by omega) statement 81)
    (noPublicChild : ∀ message ∈ statement.publicSend, message ⟨0,by omega⟩ ≠ childInputTag.toUInt64)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (message : Message source.data.config.bus_words) (received : TraceReceived trace message)
    (tag : message ⟨0,by omega⟩ = childInputTag.toUInt64) :
    ∃ ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1,
      (child.toConcrete source.data.config.bus_words).toAbstract.relation ports ∧ ports.send 1 = message := by
  obtain ⟨receiver,step,input,received⟩ := received
  rcases sender_of_receive trace valid receiver step input with boundary | ⟨id,visit,output,matched⟩
  · exact False.elim (noPublicChild message (received ▸ boundary) tag)
  · have matched := matched.trans received
    have allowed := buses.childSend.allowed inputs callers (by decide) width noAxis noCoordinate trace valid id visit output
      ((congrFun matched _).trans tag)
    simp only [List.mem_singleton,Prod.mk.injEq] at allowed
    have raw : source.data.components[id.val]? = some (.r1cs child) := by
      simpa only [allowed.1] using partition.child
    have identity : source.toConcrete.toAbstract id = (child.toConcrete source.data.config.bus_words).toAbstract := by
      unfold Program.toAbstract
      rw [source.component_eq id child raw]
    let ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1 :=
      AbstractPermCS.Component.castPorts identity (trace.ports id visit)
    have localValid := AbstractPermCS.Component.castPorts_relation identity (trace.ports id visit) (valid.1 id visit)
    have last : Fin.cast (congrArg AbstractPermCS.Component.n_send identity) output = (1 : Fin 2) := Fin.ext allowed.2
    have preserved := AbstractPermCS.Component.castPorts_send identity (trace.ports id visit) output
    rw [last] at preserved
    exact ⟨ports,localValid,preserved.trans matched⟩

theorem child_request_proper {source : CheckedProgram} (partition : CertifiedPartition source)
    (buses : CertifiedIntakeBuses source) (inputs : CertifiedMaskInputs source) (callers : CertifiedCallers source)
    (additions : CertifiedAdditions) (width : 9 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (noAxis : NoPublicCall (by omega) statement 79) (noCoordinate : NoPublicCall (by omega) statement 81)
    (noPublicChild : ∀ message ∈ statement.publicSend, message ⟨0,by omega⟩ ≠ childInputTag.toUInt64)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (message : Message source.data.config.bus_words) (received : TraceReceived trace message)
    (tag : message ⟨0,by omega⟩ = childInputTag.toUInt64) :
    2+(message ⟨1,by omega⟩).toNat ≤ (message ⟨2,by omega⟩).toNat := by
  obtain ⟨ports,localValid,matched⟩ := child_request_source partition buses inputs callers width noAxis noCoordinate
    noPublicChild trace valid message received tag
  have proper := child_cursor_proper additions (by omega) ports localValid
  have links := child_subrange width ports localValid
  have first := congrArg UInt64.toNat (links.2.1.symm.trans (congrFun matched ⟨1,by omega⟩))
  have finish := congrArg UInt64.toNat (links.2.2.1.symm.trans (congrFun matched ⟨2,by omega⟩))
  dsimp only at proper
  omega

/-- Every intake, including an unrooted one, has at least two rows. Its
terminal cannot absorb an initial WALK message with child index zero. -/
theorem intake_start_positive {source : CheckedProgram} (checked : CertifiedIntake source)
    (partition : CertifiedPartition source) (buses : CertifiedIntakeBuses source)
    (inputs : CertifiedMaskInputs source) (callers : CertifiedCallers source) (additions : CertifiedAdditions)
    (width : 9 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (noAxis : NoPublicCall (by omega) statement 79) (noCoordinate : NoPublicCall (by omega) statement 81)
    (noPublicChild : ∀ message ∈ statement.publicSend, message ⟨0,by omega⟩ ≠ childInputTag.toUInt64)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (ports : AbstractPermCS.Ports (Message source.data.config.bus_words)
      checked.start.component.sends.size checked.start.component.receives.size)
    (localValid : (checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation ports)
    (received : TraceReceived trace (ports.receive checked.input.slot)) :
    2 ≤ (ports.send checked.publicData.slot ⟨2,by omega⟩).toNat := by
  have shape : checked.start.component.receives[checked.input.slot].getD 0 (.constant 0) = .constant childInputTag :=
    congrArg (fun p : Array PortWord => p.getD 0 (.constant 0)) checked.input.shape
  have tag := received_constant checked.start.component ports localValid checked.input.slot ⟨0,by omega⟩ childInputTag shape
  have proper := child_request_proper partition buses inputs callers additions width noAxis noCoordinate noPublicChild
    trace valid (ports.receive checked.input.slot) received tag
  have length := intake_start_length checked (by omega) ports localValid
  omega

end RCSModel.Recursive.Components
