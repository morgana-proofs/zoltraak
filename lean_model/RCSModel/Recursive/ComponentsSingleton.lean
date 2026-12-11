module

public import RCSModel.Recursive.ComponentsSignerROM
public import RCSModel.Recursive.ComponentsEvents
public import RCSModel.XMSS.Dispatch

/-! A singleton cursor's actual XMSS call authenticates exactly the signer at
that public address before entering WOTS and the Merkle-path components. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

theorem singleton_xmss_row {program : CheckedProgram}
    (dispatch : CertifiedDispatch program) (calls : CertifiedCalls program)
    (rom : ProgramRomPolicy program) (inputs : CertifiedMaskInputs program) (callers : CertifiedCallers program)
    {dimension} (statement : RecursiveStatement dimension)
    (wellFormed : statement.WellFormed program.data.config.bus_words)
    (domain : LeanVM.Protocol.Digest256) (entry : UInt64) (notAxis : entry ≠ 79) (notCoordinate : entry ≠ 81)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract
      (statement.boundary program.data.config.bus_words entry domain) trace)
    (request : Message program.data.config.bus_words) (sent : TraceSent trace request)
    (tag : request ⟨0,by have := wellFormed.2.2; omega⟩ = 0)
    (key : request ⟨1,by have := wellFormed.2.2; omega⟩ = 3) :
    ∃ i : Fin statement.signers.size,
      ∃ ports : AbstractPermCS.Ports (Message program.data.config.bus_words) 2 2,
        (verifyDispatcher.toConcrete program.data.config.bus_words).toAbstract.relation ports ∧
        ports.receive 0 = request ∧
        ports.receive 1 = busMessage program.data.config.bus_words 2 i.val.toUInt64 statement.signers[i].toList ∧
        i.val = (request ⟨2,by have := wellFormed.2.2; omega⟩).toNat := by
  have width : 10 ≤ program.data.config.bus_words := wellFormed.2.2
  obtain ⟨sender,step,output,sent⟩ := sent
  obtain ⟨id,visit,input,matched⟩ := receive_of_send trace valid rfl sender step output
  rw [sent] at matched
  have allowed := calls.xmss.allowed (by omega) id (trace.ports id visit) (valid.1 id visit) input
    ((congrFun matched _).trans tag) ((congrFun matched _).trans key)
  simp only [List.mem_singleton,Prod.mk.injEq] at allowed
  have source : program.data.components[id.val]? = some (.r1cs verifyDispatcher) := by
    simpa only [allowed.1] using dispatch.identity
  have identity : program.toConcrete.toAbstract id =
      (verifyDispatcher.toConcrete program.data.config.bus_words).toAbstract := by
    unfold Program.toAbstract
    rw [program.component_eq id verifyDispatcher source]
  let ports : AbstractPermCS.Ports (Message program.data.config.bus_words) 2 2 :=
    AbstractPermCS.Component.castPorts identity (trace.ports id visit)
  have localValid := AbstractPermCS.Component.castPorts_relation identity (trace.ports id visit) (valid.1 id visit)
  have received : ports.receive 0 = request := by
    have preserved := AbstractPermCS.Component.castPorts_receive identity (trace.ports id visit) input
    have first : Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) input = (0 : Fin 2) :=
      Fin.ext allowed.2
    rw [first] at preserved
    exact preserved.trans matched
  let romSlot := Fin.cast (congrArg AbstractPermCS.Component.n_receive identity).symm (1 : Fin 2)
  have preserved : ports.receive 1 = (trace.ports id visit).receive romSlot :=
    AbstractPermCS.Component.castPorts_receive identity (trace.ports id visit) romSlot
  have romTag : (trace.ports id visit).receive romSlot ⟨0,by omega⟩ = 2 :=
    (congrFun preserved _).symm.trans (verifyDispatcher_targets (by omega) ports localValid).1
  obtain ⟨i,signer⟩ := rom_receive_signer rom inputs callers statement (by omega) domain entry notAxis notCoordinate
    trace valid id visit romSlot romTag
  have signerLocal := preserved.trans signer
  have address : ports.receive 1 ⟨1,by omega⟩ = ports.receive 0 ⟨2,by omega⟩ := by
    obtain ⟨frame,_,receivedWords⟩ := port_bindings verifyDispatcher ports localValid
    apply word_to_F128_injective
    exact (receivedWords (1 : Fin 2) ⟨1,by omega⟩).trans
      (receivedWords (0 : Fin 2) ⟨2,by omega⟩).symm
  have fields := signer_message_fields statement wellFormed i (ports.receive 1) signerLocal
  refine ⟨i,ports,localValid,received,signerLocal,?_⟩
  exact fields.1.symm.trans (congrArg UInt64.toNat (address.trans (congrFun received _)))

end RCSModel.Recursive.Components
