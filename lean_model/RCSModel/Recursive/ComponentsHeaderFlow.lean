module

public import RCSModel.Recursive.ComponentsHeaderRows

/-! Follow actual rebased row sends into the child-header consumer, retaining
the real boundary and serialization-word sends of that same visit. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem header_row_of_send {source : CheckedProgram} (checked : CertifiedHeaderRows source)
    (width : 1 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (noPublicReceive : statement.publicReceive = 0) (message : Message source.data.config.bus_words)
    (sent : TraceSent trace message) (tag : message ⟨0,by omega⟩ = publicRowTag.toUInt64) :
    ∃ ports : AbstractPermCS.Ports (Message source.data.config.bus_words)
        checked.source.component.sends.size checked.source.component.receives.size,
      (checked.source.component.toConcrete source.data.config.bus_words).toAbstract.relation ports ∧
      ports.receive checked.input.slot = message ∧
      TraceSent trace (ports.send checked.boundary.slot) ∧
      ∀ word : Fin 9, TraceSent trace (ports.send (checked.word word).slot) := by
  obtain ⟨sender,step,output,sent⟩ := sent
  obtain ⟨id,visit,input,matched⟩ := receive_of_send trace valid noPublicReceive sender step output
  rw [sent] at matched
  have allowed := checked.receivers.allowed width id (trace.ports id visit) (valid.1 id visit) input
    ((congrFun matched _).trans tag)
  simp only [List.mem_singleton,Prod.mk.injEq] at allowed
  have raw : source.data.components[id.val]? = some (.r1cs checked.source.component) := by
    simpa only [allowed.1] using checked.source.identity
  have identity : source.toConcrete.toAbstract id =
      (checked.source.component.toConcrete source.data.config.bus_words).toAbstract := by
    unfold Program.toAbstract
    rw [source.component_eq id checked.source.component raw]
  let ports := AbstractPermCS.Component.castPorts identity (trace.ports id visit)
  have localValid := AbstractPermCS.Component.castPorts_relation identity (trace.ports id visit) (valid.1 id visit)
  have firstInput : Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) input = checked.input.slot :=
    Fin.ext (allowed.2.trans checked.inputIndex.symm)
  have preserved := AbstractPermCS.Component.castPorts_receive identity (trace.ports id visit) input
  rw [firstInput] at preserved
  refine ⟨ports,localValid,preserved.trans matched,?_,?_⟩
  · exact ⟨id,visit,Fin.cast (congrArg AbstractPermCS.Component.n_send identity).symm checked.boundary.slot,rfl⟩
  · intro word
    exact ⟨id,visit,Fin.cast (congrArg AbstractPermCS.Component.n_send identity).symm (checked.word word).slot,rfl⟩

/-- The same authenticated row enters both child verification and the header
hash's nine word edges. The first edge is the row's explicit length eight. -/
theorem IntakeExecution.serialized_segment {source dimension} (run : IntakeExecution source dimension)
    (header : CertifiedHeaderRows source)
    (a : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size)
    (ha : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation a)
    (actualA : TraceReceived run.trace (a.receive run.checked.input.slot)) :
    ∀ j, j < (a.send run.checked.publicData.slot ⟨2,by have := run.width; omega⟩).toNat →
      ∃ parent : Fin run.statement.signers.size,
        parent.val = (a.receive run.checked.input.slot ⟨1,by have := run.width; omega⟩).toNat+j ∧
        ∃ ports : AbstractPermCS.Ports (Message source.data.config.bus_words)
            header.source.component.sends.size header.source.component.receives.size,
          (header.source.component.toConcrete source.data.config.bus_words).toAbstract.relation ports ∧
          TraceSent run.trace (ports.send header.boundary.slot) ∧
          (∀ word : Fin 9, TraceSent run.trace (ports.send (header.word word).slot)) ∧
          (ports.send header.boundary.slot ⟨3,by have := run.width; omega⟩).toNat = j ∧
          ports.send (header.word ⟨0,by decide⟩).slot ⟨4,by have := run.width; omega⟩ = 8 ∧
          ∀ word : Fin 8, ports.send (header.word ⟨1+word.val,by omega⟩).slot ⟨4,by have := run.width; omega⟩ =
            run.statement.signers[parent][word] := by
  have width : 12 ≤ source.data.config.bus_words := by have h := run.wellFormed.2.1; omega
  intro j bound
  obtain ⟨parent,address,message,sent,tag,_,index,payload⟩ := run.authenticated_segment a ha actualA j bound
  obtain ⟨ports,localValid,received,boundary,words⟩ := header_row_of_send header (by omega) run.trace run.valid rfl message sent tag
  have boundaryLinks := header_row_boundary header width ports localValid
  have serialized := header_row_serialization header (by omega) ports localValid
  refine ⟨parent,address,ports,localValid,boundary,words,?_,serialized.1,?_⟩
  · have row := boundaryLinks.2.2.2 ⟨0,by decide⟩
    exact (congrArg UInt64.toNat (row.trans (congrFun received _))).trans index
  · intro word
    exact (serialized.2.1 word).trans ((congrFun received _).trans (payload word))

end RCSModel.Recursive.Components
