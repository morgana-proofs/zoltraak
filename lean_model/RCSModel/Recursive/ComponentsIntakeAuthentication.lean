module

public import RCSModel.Recursive.ComponentsIntakeWalk
public import RCSModel.Recursive.ComponentsSignerROM

/-! Every child-row emission carries the exact authenticated parent signer
data, while retaining its distinct child-relative row coordinate. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem intake_row_signer {program : CheckedProgram}
    (rom : ProgramRomPolicy program) (inputs : CertifiedMaskInputs program) (callers : CertifiedCallers program)
    {dimension} (statement : RecursiveStatement dimension)
    (wellFormed : statement.WellFormed program.data.config.bus_words) (width : 11 ≤ program.data.config.bus_words)
    (domain : LeanVM.Protocol.Digest256) (entry : UInt64) (notAxis : entry ≠ 79) (notCoordinate : entry ≠ 81)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract
      (statement.boundary program.data.config.bus_words entry domain) trace)
    (ports : AbstractPermCS.Ports (Message program.data.config.bus_words) 2 2)
    (localValid : (intakeRow.toConcrete program.data.config.bus_words).toAbstract.relation ports)
    (receipt : TraceReceived trace (ports.receive 1)) :
    ∃ i : Fin statement.signers.size,
      i.val = (ports.receive 0 ⟨3,by omega⟩).toNat ∧
      ports.send 0 ⟨2,by omega⟩ = ports.receive 0 ⟨2,by omega⟩ ∧
      ∀ j : Fin 8, ports.send 0 ⟨3+j.val,by omega⟩ = statement.signers[i][j] := by
  have links := intake_row_rebase width ports localValid
  obtain ⟨id,visit,input,matched⟩ := receipt
  have tag := (congrFun matched ⟨0,by omega⟩).trans links.1
  obtain ⟨i,signer⟩ := rom_receive_signer rom inputs callers statement (by omega) domain entry notAxis notCoordinate
    trace valid id visit input tag
  have signerLocal := matched.symm.trans signer
  have fields := signer_message_fields statement wellFormed i (ports.receive 1) signerLocal
  have address := links.2.2.2.2.2.2.1
  refine ⟨i,fields.1.symm.trans (congrArg UInt64.toNat address),links.2.2.2.2.2.1,?_⟩
  intro j
  exact (links.2.2.2.2.2.2.2 j).trans (fields.2 j)

end RCSModel.Recursive.Components
