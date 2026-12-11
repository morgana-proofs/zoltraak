module

public import RCSModel.Recursive.ComponentsIntakeTerminal
public import RCSModel.Recursive.ComponentsIntakeAuthentication

/-! Every index before the intake terminal has an actual row emission. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def RowAt {source : CheckedProgram} (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (width : 11 ≤ source.data.config.bus_words) (ordinal : UInt64) (index address : Nat) : Prop :=
  ∃ ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 2,
    (intakeRow.toConcrete source.data.config.bus_words).toAbstract.relation ports ∧
    TraceSent trace (ports.send 0) ∧ TraceReceived trace (ports.receive 1) ∧
    ports.receive 0 ⟨1,by omega⟩ = ordinal ∧
    (ports.receive 0 ⟨2,by omega⟩).toNat = index ∧
    (ports.receive 0 ⟨3,by omega⟩).toNat = address

theorem IntakeWalk.covered_endpoint {source : CheckedProgram} {checked : CertifiedIntake source}
    {trace : AbstractPermCS.Trace source.toConcrete.toAbstract}
    {input : Message source.data.config.bus_words} (walk : IntakeWalk checked trace input)
    (width : 11 ≤ source.data.config.bus_words) :
    ∃ last : AbstractPermCS.Ports (Message source.data.config.bus_words)
        checked.start.component.sends.size checked.start.component.receives.size,
      (checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation last ∧
      TraceReceived trace (last.receive checked.input.slot) ∧
      last.receive checked.last.slot ⟨1,by omega⟩ = input ⟨1,by omega⟩ ∧
      (input ⟨3,by omega⟩).toNat+(last.receive checked.last.slot ⟨2,by omega⟩).toNat =
        (last.receive checked.last.slot ⟨3,by omega⟩).toNat+(input ⟨2,by omega⟩).toNat ∧
      ∀ j, (input ⟨2,by omega⟩).toNat ≤ j → j < (last.receive checked.last.slot ⟨2,by omega⟩).toNat →
        RowAt trace width (input ⟨1,by omega⟩) j
          ((input ⟨3,by omega⟩).toNat+j-(input ⟨2,by omega⟩).toNat) := by
  induction walk with
  | terminal ports valid message received actual =>
    refine ⟨ports,valid,actual,congrFun received _,?_,?_⟩
    · rw [received]
    · intro j lower upper
      rw [received] at upper
      omega

  | row ports localValid message received output rom rest ih =>
    obtain ⟨last,lastValid,actual,ordinal,offset,covered⟩ := ih
    have progress := intake_row_progress checked (by omega) ports localValid
    have links := intake_row_rebase width ports localValid
    have child := links.2.2.2.2.1
    rw [received] at progress child
    rw [child] at ordinal
    refine ⟨last,lastValid,actual,ordinal,by omega,?_⟩
    intro j lower upper
    by_cases current : (message ⟨2,by omega⟩).toNat = j
    · refine ⟨ports,localValid,output,rom,congrFun received _,?_,?_⟩
      · exact (congrArg UInt64.toNat (congrFun received _)).trans current
      · have same := congrArg UInt64.toNat (congrFun received ⟨3,by omega⟩)
        omega
    · have nextLower : (ports.send 1 ⟨2,by omega⟩).toNat ≤ j := by omega
      obtain ⟨row,rowValid,rowOutput,rowRom,rowChild,rowIndex,rowAddress⟩ := covered j nextLower upper
      refine ⟨row,rowValid,rowOutput,rowRom,rowChild.trans child,rowIndex,?_⟩
      omega

/-- Every relative child index before the claimed length is produced by an
actual row step at the corresponding parent address. -/
theorem IntakeWalk.covers_own_segment {source dimension} (run : IntakeExecution source dimension)
    (a : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size)
    (ha : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation a)
    (actualA : TraceReceived run.trace (a.receive run.checked.input.slot))
    (walk : IntakeWalk run.checked run.trace (a.send run.checked.first.slot)) :
    ∀ j, j < (a.send run.checked.publicData.slot ⟨2,by have := run.width; omega⟩).toNat →
      RowAt run.trace run.width (a.receive run.checked.input.slot ⟨3,by have := run.width; omega⟩) j
        ((a.receive run.checked.input.slot ⟨1,by have := run.width; omega⟩).toNat+j) := by
  have width := run.width
  obtain ⟨b,hb,actualB,ordinal,offset,covered⟩ := walk.covered_endpoint width
  have matched := intake_endpoint_matches run a ha actualA b hb actualB ordinal offset
  have al := intake_start_links run.checked (by omega) a ha
  intro j bound
  have upper : j < (b.receive run.checked.last.slot ⟨2,by omega⟩).toNat := by rwa [matched.2.1]
  have lower : (a.send run.checked.first.slot ⟨2,by omega⟩).toNat ≤ j := by rw [al.2.1]; simp
  have result := covered j lower upper
  simpa only [al.1,al.2.2.1,al.2.1,UInt64.toNat_zero,Nat.sub_zero] using result

end RCSModel.Recursive.Components
