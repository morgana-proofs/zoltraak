module

public import RCSModel.Recursive.ComponentsIntakeExecution

/-! Initial WALK receipts can only be real row steps, and their parent-ROM
receipt uniquely identifies the underlying component visit. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

structure InitialRowPeer {source dimension} (run : IntakeExecution source dimension)
    (input : AbstractPermCS.ReceiveOccurrence run.trace) where
  rom : AbstractPermCS.ReceiveOccurrence run.trace
  tag : rom.message ⟨0,by have := run.width; omega⟩ = 2
  address : rom.message ⟨1,by have := run.width; omega⟩ = input.message ⟨3,by have := run.width; omega⟩
  visit : rom.visit = input.visit
  inputPort : input.2.2.val = 0

theorem initial_row_peer {source dimension} (run : IntakeExecution source dimension)
    (input : AbstractPermCS.ReceiveOccurrence run.trace)
    (tag : input.message ⟨0,by have := run.width; omega⟩ = rowsTag.toUInt64)
    (zero : input.message ⟨2,by have := run.width; omega⟩ = 0) :
    Nonempty (InitialRowPeer run input) := by
  have width := run.width
  have allowed := run.buses.rowsReceive.allowed (by omega) input.1 (run.trace.ports input.1 input.2.1)
    (run.valid.1 input.1 input.2.1) input.2.2 tag
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at allowed
  rcases allowed with ⟨start,index⟩ | ⟨row,index⟩
  · have raw : source.data.components[input.1.val]? = some (.r1cs run.checked.start.component) := by
      simpa only [start] using run.checked.start.identity
    have identity : source.toConcrete.toAbstract input.1 =
        (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract := by
      unfold Program.toAbstract
      rw [source.component_eq input.1 run.checked.start.component raw]
    let ports := AbstractPermCS.Component.castPorts identity (run.trace.ports input.1 input.2.1)
    have localValid := AbstractPermCS.Component.castPorts_relation identity (run.trace.ports input.1 input.2.1)
      (run.valid.1 input.1 input.2.1)
    have last : Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) input.2.2 = run.checked.last.slot :=
      Fin.ext (index.trans run.checked.lastIndex.symm)
    have preserved := AbstractPermCS.Component.castPorts_receive identity (run.trace.ports input.1 input.2.1) input.2.2
    rw [last] at preserved
    have actual : TraceReceived run.trace (ports.receive run.checked.input.slot) :=
      ⟨input.1,input.2.1,Fin.cast (congrArg AbstractPermCS.Component.n_receive identity).symm run.checked.input.slot,rfl⟩
    have positive := run.terminal_positive ports localValid actual
    have links := intake_start_links run.checked (by omega) ports localValid
    have countZero := links.2.2.2.2.1.symm.trans ((congrFun preserved _).trans zero)
    rw [countZero] at positive
    simp at positive
  · have raw : source.data.components[input.1.val]? = some (.r1cs intakeRow) := by
      simpa only [row] using run.checked.row
    have identity : source.toConcrete.toAbstract input.1 = (intakeRow.toConcrete source.data.config.bus_words).toAbstract := by
      unfold Program.toAbstract
      rw [source.component_eq input.1 intakeRow raw]
    let ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 2 :=
      AbstractPermCS.Component.castPorts identity (run.trace.ports input.1 input.2.1)
    have localValid := AbstractPermCS.Component.castPorts_relation identity (run.trace.ports input.1 input.2.1)
      (run.valid.1 input.1 input.2.1)
    have first : Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) input.2.2 = (0 : Fin 2) := Fin.ext index
    have preserved := AbstractPermCS.Component.castPorts_receive identity (run.trace.ports input.1 input.2.1) input.2.2
    rw [first] at preserved
    let peer : AbstractPermCS.ReceiveOccurrence run.trace :=
      ⟨input.1,input.2.1,Fin.cast (congrArg AbstractPermCS.Component.n_receive identity).symm (1 : Fin 2)⟩
    have rom : ports.receive 1 = peer.message :=
      AbstractPermCS.Component.castPorts_receive identity (run.trace.ports input.1 input.2.1) peer.2.2
    have links := intake_row_rebase width ports localValid
    exact ⟨⟨peer,(congrFun rom _).symm.trans links.1,
      (congrFun rom _).symm.trans (links.2.2.2.2.2.2.1.trans (congrFun preserved _)),rfl,index⟩⟩

theorem initial_receipt_unique {source dimension} (run : IntakeExecution source dimension)
    (a b : AbstractPermCS.ReceiveOccurrence run.trace)
    (tag : a.message ⟨0,by have := run.width; omega⟩ = rowsTag.toUInt64)
    (zero : a.message ⟨2,by have := run.width; omega⟩ = 0) (same : a.message = b.message) : a = b := by
  obtain ⟨pa⟩ := initial_row_peer run a tag zero
  obtain ⟨pb⟩ := initial_row_peer run b ((congrFun same _).symm.trans tag) ((congrFun same _).symm.trans zero)
  have address := pa.address.trans ((congrFun same _).trans pb.address.symm)
  have peers := rom_address_unique run.rom run.inputs run.callers run.statement run.wellFormed run.domain run.entry
    run.notAxis run.notCoordinate run.trace run.valid pa.rom pb.rom pa.tag pb.tag address
  have visits := pa.visit.symm.trans ((congrArg AbstractPermCS.ReceiveOccurrence.visit peers).trans pb.visit)
  exact AbstractPermCS.ReceiveOccurrence.eq_of_visit_port a b visits (pa.inputPort.trans pb.inputPort.symm)

/-- The first WALK message of an intake can be sent only once. Balance transfers
the unique authenticated ROM occurrence back to the actual send occurrence. -/
theorem initial_send_unique {source dimension} (run : IntakeExecution source dimension)
    (a b : AbstractPermCS.SendOccurrence run.trace)
    (tag : a.message ⟨0,by have := run.width; omega⟩ = rowsTag.toUInt64)
    (zero : a.message ⟨2,by have := run.width; omega⟩ = 0) (same : a.message = b.message) : a = b := by
  have receives : run.trace.internalReceives.count a.message ≤ 1 := by
    apply run.trace.receive_count_le_one a.message
    intro left right hl hr
    exact initial_receipt_unique run left right ((congrFun hl _).trans tag)
      ((congrFun hl _).trans zero) (hl.trans hr.symm)
  have sends := (run.valid.send_count_le_receives rfl a.message).trans receives
  exact run.trace.send_unique a.message sends a b rfl same.symm

end RCSModel.Recursive.Components
