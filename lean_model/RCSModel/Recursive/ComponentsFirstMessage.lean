module

public import RCSModel.Recursive.ComponentsIntakeRules

/-! The first row-walk message depends only on the intake's public range and
ordinal, independently of the nondeterministic child proof and carried claims. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def firstMessage (bus : Nat) (ordinal start : UInt64) : Message bus :=
  fun word => if word.val = 0 then rowsTag.toUInt64 else
    if word.val = 1 then ordinal else if word.val = 3 then start else 0

theorem intake_first_message {program : CheckedProgram} (checked : CertifiedIntake program) (width : 8 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) checked.start.component.sends.size checked.start.component.receives.size)
    (valid : (checked.start.component.toConcrete bus).toAbstract.relation ports) :
    ports.send checked.first.slot = firstMessage bus (ports.receive checked.input.slot ⟨3,by omega⟩)
      (ports.receive checked.input.slot ⟨1,by omega⟩) := by
  have links := intake_start_links checked width ports valid
  funext word
  by_cases zero : word.val = 0
  · have same : word = ⟨0,by omega⟩ := Fin.ext zero
    rw [same]
    exact checked.first.sent_constant (component := checked.start.component) ports valid _ rowsTag rfl
  by_cases one : word.val = 1
  · have same : word = ⟨1,by omega⟩ := Fin.ext one
    rw [same]
    exact links.1
  by_cases three : word.val = 3
  · have same : word = ⟨3,by omega⟩ := Fin.ext three
    rw [same]
    exact links.2.2.1
  have shape : intakeStartFirst.getD word.val (.constant 0) = .constant 0 := by
    by_cases two : word.val = 2
    · rw [two]; rfl
    · have outside : intakeStartFirst.size ≤ word.val := by change 4 ≤ word.val; omega
      simp only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none outside,Option.getD_none]
  have actual := checked.first.sent_constant (component := checked.start.component) ports valid word 0 shape
  simpa only [firstMessage,zero,one,three,ite_false,show (0 : Nat).toUInt64 = (0 : UInt64) from rfl] using actual

end RCSModel.Recursive.Components
