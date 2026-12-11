module

public import RCSModel.Recursive.ComponentsChildRequest
public import RCSModel.Recursive.ComponentsReadOnce

/-! The existing concrete intake hypotheses packaged once. No traversal,
honest witness generation or terminal-uniqueness premise is part of the state. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

structure IntakeExecution (source : CheckedProgram) (dimension : Nat) where
  checked : CertifiedIntake source
  partition : CertifiedPartition source
  receivers : CertifiedReceivers source
  buses : CertifiedIntakeBuses source
  inputs : CertifiedMaskInputs source
  callers : CertifiedCallers source
  additions : CertifiedAdditions
  rom : ProgramRomPolicy source
  statement : RecursiveStatement dimension
  wellFormed : statement.WellFormed source.data.config.bus_words
  domain : LeanVM.Protocol.Digest256
  entry : UInt64
  notAxis : entry ≠ 79
  notCoordinate : entry ≠ 81
  trace : AbstractPermCS.Trace source.toConcrete.toAbstract
  valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract
    (statement.boundary source.data.config.bus_words entry domain) trace

theorem IntakeExecution.width {source dimension} (run : IntakeExecution source dimension) :
    11 ≤ source.data.config.bus_words := by
  have h := run.wellFormed.2.1
  omega

theorem IntakeExecution.noAxis {source dimension} (run : IntakeExecution source dimension) :
    NoPublicCall (by have := run.width; omega)
      (run.statement.boundary source.data.config.bus_words run.entry run.domain) 79 :=
  RecursiveStatement.noPublicCall run.statement (by have := run.width; omega) _ _ run.notAxis _

theorem IntakeExecution.noCoordinate {source dimension} (run : IntakeExecution source dimension) :
    NoPublicCall (by have := run.width; omega)
      (run.statement.boundary source.data.config.bus_words run.entry run.domain) 81 :=
  RecursiveStatement.noPublicCall run.statement (by have := run.width; omega) _ _ run.notCoordinate _

theorem IntakeExecution.noPublicChild {source dimension} (run : IntakeExecution source dimension) :
    ∀ message ∈ (run.statement.boundary source.data.config.bus_words run.entry run.domain).publicSend,
      message ⟨0,by have := run.width; omega⟩ ≠ childInputTag.toUInt64 :=
  RecursiveStatement.noPublicTag run.statement (by have := run.width; omega) _ _ _ (by decide) (by decide)

theorem IntakeExecution.terminal_positive {source dimension} (run : IntakeExecution source dimension)
    (ports : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size)
    (valid : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation ports)
    (received : TraceReceived run.trace (ports.receive run.checked.input.slot)) :
    2 ≤ (ports.send run.checked.publicData.slot ⟨2,by have := run.width; omega⟩).toNat :=
  intake_start_positive run.checked run.partition run.buses run.inputs run.callers run.additions
    (by have := run.width; omega) run.noAxis run.noCoordinate run.noPublicChild run.trace run.valid ports valid received

end RCSModel.Recursive.Components
