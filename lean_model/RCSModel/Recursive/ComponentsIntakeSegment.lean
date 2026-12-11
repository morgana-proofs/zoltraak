module

public import RCSModel.Recursive.ComponentsIntakeCoverage

/-! Child public rows are exactly the contiguous authenticated parent segment
chosen by the actual intake request. No independent row-walk witness is assumed. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem IntakeExecution.intake_walk {source dimension} (run : IntakeExecution source dimension)
    (ports : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size)
    (valid : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation ports)
    (actual : TraceReceived run.trace (ports.receive run.checked.input.slot)) :
    IntakeWalk run.checked run.trace (ports.send run.checked.first.slot) := by
  obtain ⟨origin⟩ := intake_origin run ports valid actual
  have sent : TraceSent run.trace (ports.send run.checked.first.slot) :=
    ⟨origin.first.1,origin.first.2.1,origin.first.2.2,origin.sent⟩
  have shape := intake_first_message run.checked (by have := run.width; omega) ports valid
  have tag : ports.send run.checked.first.slot ⟨0,by have := run.width; omega⟩ = rowsTag.toUInt64 := congrFun shape _
  exact intake_walk_exists run.checked run.buses run.width run.trace run.valid rfl _ sent tag

theorem IntakeExecution.segment_rows {source dimension} (run : IntakeExecution source dimension)
    (a : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size)
    (ha : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation a)
    (actualA : TraceReceived run.trace (a.receive run.checked.input.slot)) :
    ∀ j, j < (a.send run.checked.publicData.slot ⟨2,by have := run.width; omega⟩).toNat →
      RowAt run.trace run.width (a.receive run.checked.input.slot ⟨3,by have := run.width; omega⟩) j
        ((a.receive run.checked.input.slot ⟨1,by have := run.width; omega⟩).toNat+j) :=
  (run.intake_walk a ha actualA).covers_own_segment run a ha actualA

/-- Each actual child-relative row has precisely the eight parent signer words
at start+j. The returned message is an actual PUBLIC_ROW send in the trace. -/
theorem IntakeExecution.authenticated_segment {source dimension} (run : IntakeExecution source dimension)
    (a : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size)
    (ha : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation a)
    (actualA : TraceReceived run.trace (a.receive run.checked.input.slot)) :
    ∀ j, j < (a.send run.checked.publicData.slot ⟨2,by have := run.width; omega⟩).toNat →
      ∃ parent : Fin run.statement.signers.size,
        parent.val = (a.receive run.checked.input.slot ⟨1,by have := run.width; omega⟩).toNat+j ∧
        ∃ message : Message source.data.config.bus_words, TraceSent run.trace message ∧
          message ⟨0,by have := run.width; omega⟩ = publicRowTag.toUInt64 ∧
          message ⟨1,by have := run.width; omega⟩ = a.receive run.checked.input.slot ⟨3,by have := run.width; omega⟩ ∧
          (message ⟨2,by have := run.width; omega⟩).toNat = j ∧
          ∀ word : Fin 8, message ⟨3+word.val,by have := run.width; omega⟩ = run.statement.signers[parent][word] := by
  have width := run.width
  intro j bound
  obtain ⟨row,rowValid,output,rom,child,index,address⟩ := run.segment_rows a ha actualA j bound
  obtain ⟨parent,parentIndex,rowIndex,payload⟩ := intake_row_signer run.rom run.inputs run.callers run.statement
    run.wellFormed width run.domain run.entry run.notAxis run.notCoordinate run.trace run.valid row rowValid rom
  have links := intake_row_rebase width row rowValid
  exact ⟨parent,parentIndex.trans address,row.send 0,output,links.2.1,
    links.2.2.2.1.trans child,(congrArg UInt64.toNat rowIndex).trans index,payload⟩

end RCSModel.Recursive.Components
