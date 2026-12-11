module

public import RCSModel.Recursive.ComponentsIntakeEvents

/-! The actual child-row bus admits a finite walk, with exact natural rebasing
between its child index and parent ROM address. Terminal identity is separate. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

inductive IntakeWalk {source : CheckedProgram} (checked : CertifiedIntake source)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract) :
    Message source.data.config.bus_words → Prop where
  | terminal (ports : AbstractPermCS.Ports (Message source.data.config.bus_words)
        checked.start.component.sends.size checked.start.component.receives.size)
      (valid : (checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation ports)
      (message : Message source.data.config.bus_words) (received : ports.receive checked.last.slot = message)
      (input : TraceReceived trace (ports.receive checked.input.slot)) :
      IntakeWalk checked trace message
  | row (ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 2)
      (valid : (intakeRow.toConcrete source.data.config.bus_words).toAbstract.relation ports)
      (message : Message source.data.config.bus_words) (received : ports.receive 0 = message)
      (output : TraceSent trace (ports.send 0)) (rom : TraceReceived trace (ports.receive 1))
      (rest : IntakeWalk checked trace (ports.send 1)) :
      IntakeWalk checked trace message

theorem intake_walk_exists {source : CheckedProgram} (checked : CertifiedIntake source)
    (buses : CertifiedIntakeBuses source) (width : 11 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (noPublicReceive : statement.publicReceive = 0) (input : Message source.data.config.bus_words)
    (sent : TraceSent trace input) (tag : input ⟨0,by omega⟩ = rowsTag.toUInt64) :
    IntakeWalk checked trace input := by
  suffices main : ∀ budget (message : Message source.data.config.bus_words),
      budget = 2^64-(message ⟨2,by omega⟩).toNat → TraceSent trace message →
      message ⟨0,by omega⟩ = rowsTag.toUInt64 → IntakeWalk checked trace message by
    exact main _ input rfl sent tag
  intro budget
  induction budget using Nat.strong_induction_on with
  | ind budget ih =>
    intro message measure sent tag
    cases intake_event checked buses (by omega) trace valid noPublicReceive message sent tag with
    | terminal ports localValid received input => exact .terminal ports localValid message received input
    | row ports localValid received nextSent output rom =>
      have increment := (intake_row_progress checked (by omega) ports localValid).1
      rw [received] at increment
      have cap : (ports.send 1 ⟨2,by omega⟩).toNat < 2^64 := (ports.send 1 ⟨2,by omega⟩).toBitVec.isLt
      have smaller : 2^64-(ports.send 1 ⟨2,by omega⟩).toNat < budget := by omega
      have nextTag := sent_constant intakeRow ports localValid (1 : Fin 2) ⟨0,by omega⟩ rowsTag rfl
      exact .row ports localValid message received output rom (ih _ smaller _ rfl nextSent nextTag)

/-- Every finite actual walk retains its child ordinal and translation offset.
The terminal may initially be an arbitrary intake start with that same pair;
read-once multiplicity is needed to identify it with the initiating start. -/
theorem IntakeWalk.endpoint {source : CheckedProgram} {checked : CertifiedIntake source}
    {trace : AbstractPermCS.Trace source.toConcrete.toAbstract}
    {input : Message source.data.config.bus_words} (walk : IntakeWalk checked trace input)
    (width : 11 ≤ source.data.config.bus_words) :
    ∃ ports : AbstractPermCS.Ports (Message source.data.config.bus_words)
        checked.start.component.sends.size checked.start.component.receives.size,
      (checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation ports ∧
      TraceReceived trace (ports.receive checked.input.slot) ∧
      ports.receive checked.last.slot ⟨1,by omega⟩ = input ⟨1,by omega⟩ ∧
      (input ⟨2,by omega⟩).toNat ≤ (ports.receive checked.last.slot ⟨2,by omega⟩).toNat ∧
      (input ⟨3,by omega⟩).toNat+(ports.receive checked.last.slot ⟨2,by omega⟩).toNat =
        (ports.receive checked.last.slot ⟨3,by omega⟩).toNat+(input ⟨2,by omega⟩).toNat := by
  induction walk with
  | terminal ports valid message received input =>
    exact ⟨ports,valid,input,congrFun received _,by rw [received],by rw [received]⟩
  | row ports localValid message received output rom rest ih =>
    obtain ⟨last,lastValid,input,ordinal,bound,offset⟩ := ih
    have progress := intake_row_progress checked (by omega) ports localValid
    have links := intake_row_rebase width ports localValid
    have child := links.2.2.2.2.1
    rw [received] at progress child
    rw [child] at ordinal
    refine ⟨last,lastValid,input,ordinal,?_,?_⟩ <;> omega

end RCSModel.Recursive.Components
