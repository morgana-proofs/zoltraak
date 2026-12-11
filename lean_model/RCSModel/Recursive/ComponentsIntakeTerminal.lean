module

public import RCSModel.Recursive.ComponentsIntakeOrigins

/-! The finite child walk terminates at its own intake boundary. Uniqueness is
derived from actual read-once multiplicities, with disconnected visits allowed. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem intake_endpoint_matches {source dimension} (run : IntakeExecution source dimension)
    (a : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size)
    (ha : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation a)
    (actualA : TraceReceived run.trace (a.receive run.checked.input.slot))
    (b : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size)
    (hb : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation b)
    (actualB : TraceReceived run.trace (b.receive run.checked.input.slot))
    (ordinal : b.receive run.checked.last.slot ⟨1,by have := run.width; omega⟩ = a.send run.checked.first.slot ⟨1,by have := run.width; omega⟩)
    (offset : (a.send run.checked.first.slot ⟨3,by have := run.width; omega⟩).toNat+
        (b.receive run.checked.last.slot ⟨2,by have := run.width; omega⟩).toNat =
      (b.receive run.checked.last.slot ⟨3,by have := run.width; omega⟩).toNat+
        (a.send run.checked.first.slot ⟨2,by have := run.width; omega⟩).toNat) :
      b.receive run.checked.input.slot = a.receive run.checked.input.slot ∧
      b.receive run.checked.last.slot ⟨2,by have := run.width; omega⟩ =
        a.send run.checked.publicData.slot ⟨2,by have := run.width; omega⟩ ∧
      b.receive run.checked.last.slot ⟨3,by have := run.width; omega⟩ =
        a.receive run.checked.input.slot ⟨2,by have := run.width; omega⟩ := by
  have width := run.width
  have al := intake_start_links run.checked (by omega) a ha
  have bl := intake_start_links run.checked (by omega) b hb
  have lenA := intake_start_length run.checked (by omega) a ha
  have lenB := intake_start_length run.checked (by omega) b hb
  rw [al.2.2.1,bl.2.2.2.2.1,bl.2.2.2.2.2.1,al.2.1] at offset
  have sameStart : a.receive run.checked.input.slot ⟨1,by omega⟩ = b.receive run.checked.input.slot ⟨1,by omega⟩ :=
    UInt64.toNat.inj (by simp only [UInt64.toNat_zero,add_zero] at offset; omega)
  have sameOrdinal := al.1.symm.trans (ordinal.symm.trans bl.2.2.2.1)
  have sameInput := intake_inputs_unique run a b ha hb actualA actualB sameOrdinal sameStart
  rw [← sameInput] at lenB
  have sameCount : b.send run.checked.publicData.slot ⟨2,by omega⟩ = a.send run.checked.publicData.slot ⟨2,by omega⟩ :=
    UInt64.toNat.inj (by omega)
  exact ⟨sameInput.symm,bl.2.2.2.2.1.trans sameCount,
    bl.2.2.2.2.2.1.trans (congrFun sameInput.symm _)⟩

theorem IntakeWalk.terminal_matches {source dimension} (run : IntakeExecution source dimension)
    (a : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size)
    (ha : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation a)
    (actualA : TraceReceived run.trace (a.receive run.checked.input.slot))
    (walk : IntakeWalk run.checked run.trace (a.send run.checked.first.slot)) :
    ∃ b : AbstractPermCS.Ports (Message source.data.config.bus_words)
        run.checked.start.component.sends.size run.checked.start.component.receives.size,
      (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation b ∧
      b.receive run.checked.input.slot = a.receive run.checked.input.slot ∧
      b.receive run.checked.last.slot ⟨2,by have := run.width; omega⟩ =
        a.send run.checked.publicData.slot ⟨2,by have := run.width; omega⟩ ∧
      b.receive run.checked.last.slot ⟨3,by have := run.width; omega⟩ =
        a.receive run.checked.input.slot ⟨2,by have := run.width; omega⟩ := by
  obtain ⟨b,hb,actualB,ordinal,_,offset⟩ := walk.endpoint run.width
  exact ⟨b,hb,intake_endpoint_matches run a ha actualA b hb actualB ordinal offset⟩

end RCSModel.Recursive.Components
