module

public import RCSModel.Recursive.ComponentsWalk

/-! Start the actual finite partition walk from the public entry receipt. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

inductive RootEvent {source : CheckedProgram} (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (input : Message source.data.config.bus_words) : Prop where
  | root (ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1)
      (valid : (root.toConcrete source.data.config.bus_words).toAbstract.relation ports)
      (received : ports.receive 0 = input)
      (cursor : TraceSent trace (ports.send 0)) (output : TraceSent trace (ports.send 1)) : RootEvent trace input

theorem root_event {source : CheckedProgram} (descriptors : CertifiedPartition source)
    (calls : CertifiedCalls source) (width : 9 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (noPublicReceive : statement.publicReceive = 0) (input : Message source.data.config.bus_words)
    (publicMember : input ∈ statement.publicSend)
    (tag : input ⟨0,by omega⟩ = 0) (key : input ⟨1,by omega⟩ = 0) : RootEvent trace input := by
  obtain ⟨id,step,slot,matched⟩ := receive_of_public trace valid noPublicReceive input publicMember
  have kind := calls.root.allowed (by omega) id (trace.ports id step) (valid.1 id step) slot
    ((congrFun matched ⟨0,by omega⟩).trans tag) ((congrFun matched ⟨1,by omega⟩).trans key)
  have pair : id.val = 0 ∧ slot.val = 0 := by
    simpa only [List.mem_singleton,Prod.mk.injEq] using kind
  have isRoot : id.val = 0 := pair.1
  have raw : source.data.components[id.val]? = some (.r1cs root) := by
    simpa only [isRoot] using descriptors.root
  have identity : source.toConcrete.toAbstract id = (root.toConcrete source.data.config.bus_words).toAbstract := by
    unfold Program.toAbstract
    rw [source.component_eq id root raw]
  let ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1 :=
    AbstractPermCS.Component.castPorts identity (trace.ports id step)
  have localValid := AbstractPermCS.Component.castPorts_relation identity (trace.ports id step) (valid.1 id step)
  have received : ports.receive 0 = input := by
    have original := AbstractPermCS.Component.castPorts_receive identity (trace.ports id step) slot
    have zero : Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) slot = (0 : Fin 1) := Fin.eq_zero _
    rw [zero] at original
    exact original.trans matched
  apply RootEvent.root ports localValid received
  · exact ⟨id,step,Fin.cast (congrArg AbstractPermCS.Component.n_send identity).symm (0 : Fin 2),rfl⟩
  · exact ⟨id,step,Fin.cast (congrArg AbstractPermCS.Component.n_send identity).symm (1 : Fin 2),rfl⟩

/-- A public entry yields a real root visit, its actual balanced cursor walk,
and a partition of exactly all public row addresses. The walk retains the
actual singleton XMSS requests and child-proof requests. -/
theorem public_entry_partition {source : CheckedProgram} (descriptors : CertifiedPartition source)
    (calls : CertifiedCalls source) (receivers : CertifiedReceivers source) (additions : CertifiedAdditions)
    (width : 9 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (noPublicReceive : statement.publicReceive = 0) (input : Message source.data.config.bus_words)
    (publicMember : input ∈ statement.publicSend)
    (tag : input ⟨0,by omega⟩ = 0) (key : input ⟨1,by omega⟩ = 0)
    (rows : List Row) (count : (input ⟨2,by omega⟩).toNat = rows.length) :
    ∃ ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1,
      (root.toConcrete source.data.config.bus_words).toAbstract.relation ports ∧
      ports.receive 0 = input ∧ CursorWalk trace (ports.send 0) ∧
      ∃ parts, Partition rows.length rows parts := by
  have event := root_event descriptors calls width trace valid noPublicReceive input publicMember tag key
  cases event with
  | root ports localValid received cursor _ =>
    have begin := root_begin (by omega) ports localValid
    have walk := cursor_walk_exists descriptors receivers additions width trace valid noPublicReceive
      (ports.send 0) cursor begin.1
    have total : (ports.send 0 ⟨1,by omega⟩).toNat = rows.length := by
      rw [begin.2.2.2.1,received,count]
    obtain ⟨_,parts,partition⟩ := walk.partition additions width rows total
    have zero : ports.send 0 ⟨2,by omega⟩ = 0 := begin.2.1
    refine ⟨ports,localValid,received,walk,parts,?_⟩
    simpa only [zero,UInt64.toNat_zero,List.drop_zero] using partition

/-- Concrete acceptance of the pinned aggregation application's actual public
boundary yields the rooted walk and a complete partition of its signer rows. -/
theorem aggregate_partition_of_accepts {text : String}
    (application : BoundApplication text aggregatePin)
    (descriptors : CertifiedPartition application.binding.parsed)
    (calls : CertifiedCalls application.binding.parsed)
    (receivers : CertifiedReceivers application.binding.parsed) (additions : CertifiedAdditions)
    (data : RecursiveStatement aggregatePin.tensorDimension)
    (wellFormed : data.WellFormed application.binding.parsed.data.config.bus_words)
    (accepted : application.binding.program.Accepts (application.publicBoundary data)) :
    ∃ trace : AbstractPermCS.Trace application.binding.program.toAbstract,
      AbstractPermCS.Satisfies application.binding.program.toAbstract (application.publicBoundary data) trace ∧
      ∃ ports : AbstractPermCS.Ports (Message application.binding.parsed.data.config.bus_words) 2 1,
        (root.toConcrete application.binding.parsed.data.config.bus_words).toAbstract.relation ports ∧
        ports.receive 0 = busMessage application.binding.parsed.data.config.bus_words 0
          aggregatePin.entry.toUInt64 (data.publicWords aggregatePin.nativeProgramId) ∧
        CursorWalk trace (ports.send 0) ∧
        ∃ parts, Partition data.signers.size data.signers.toList parts := by
  obtain ⟨trace,_,valid⟩ := accepted
  let entry := busMessage application.binding.parsed.data.config.bus_words 0
    aggregatePin.entry.toUInt64 (data.publicWords aggregatePin.nativeProgramId)
  have width : 9 ≤ application.binding.parsed.data.config.bus_words := by
    have h := wellFormed.2.2
    omega
  have member : entry ∈ (application.publicBoundary data).publicSend := by
    simp [BoundApplication.publicBoundary, RecursiveStatement.boundary,entry]
  have tag : entry ⟨0,by omega⟩ = 0 := by simp [entry,busMessage]
  have key : entry ⟨1,by omega⟩ = 0 := by simp [entry,busMessage,aggregatePin]
  have countBound : data.signers.size < 2^64 := lt_trans wellFormed.1 (by decide)
  have countWord : data.signers.size.toUInt64.toNat = data.signers.size := by
    change data.signers.size % 2^64 = data.signers.size
    exact Nat.mod_eq_of_lt countBound
  have count : (entry ⟨2,by omega⟩).toNat = data.signers.toList.length := by
    simpa [entry,busMessage,RecursiveStatement.publicWords] using countWord
  refine ⟨trace,valid,?_⟩
  exact public_entry_partition descriptors calls receivers additions width trace valid rfl entry member tag key
    data.signers.toList count

end RCSModel.Recursive.Components
