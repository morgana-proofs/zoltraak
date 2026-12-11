module

public import RCSModel.Recursive.ComponentsEvents
public import RCSModel.Recursive.ComponentsRules

/-! A finite cursor walk extracted from message balance. Strict increases in
the unsigned address exclude an infinite continuation or a reachable cycle. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

inductive CursorWalk {source : CheckedProgram} (trace : AbstractPermCS.Trace source.toConcrete.toAbstract) :
    Message source.data.config.bus_words → Prop where
  | done (ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 0 1)
      (valid : (done.toConcrete source.data.config.bus_words).toAbstract.relation ports)
      (input : Message source.data.config.bus_words) (received : ports.receive 0 = input) : CursorWalk trace input
  | single (ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1)
      (valid : (single.toConcrete source.data.config.bus_words).toAbstract.relation ports)
      (input : Message source.data.config.bus_words) (received : ports.receive 0 = input)
      (xmss : TraceSent trace (ports.send 0))
      (rest : CursorWalk trace (ports.send 1)) : CursorWalk trace input
  | child (ports : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1)
      (valid : (child.toConcrete source.data.config.bus_words).toAbstract.relation ports)
      (input : Message source.data.config.bus_words) (received : ports.receive 0 = input)
      (proof : TraceSent trace (ports.send 1))
      (rest : CursorWalk trace (ports.send 0)) : CursorWalk trace input

/-- Message balance and the actual component equations construct the walk.
There is no independently supplied traversal or tree-correctness hypothesis. -/
theorem cursor_walk_exists {source : CheckedProgram} (descriptors : CertifiedPartition source)
    (receivers : CertifiedReceivers source) (additions : CertifiedAdditions)
    (width : 9 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (noPublicReceive : statement.publicReceive = 0) (input : Message source.data.config.bus_words)
    (sent : TraceSent trace input) (tag : input ⟨0,by omega⟩ = cursorTag.toUInt64) :
    CursorWalk trace input := by
  suffices main : ∀ budget (message : Message source.data.config.bus_words),
      budget = 2^64-(message ⟨2,by omega⟩).toNat → TraceSent trace message →
      message ⟨0,by omega⟩ = cursorTag.toUInt64 → CursorWalk trace message by
    exact main _ input rfl sent tag
  intro budget
  induction budget using Nat.strong_induction_on with
  | ind budget ih =>
    intro message measure sent tag
    have event := cursor_event descriptors receivers width trace valid noPublicReceive message sent tag
    cases event with
    | done ports localValid received => exact .done ports localValid message received
    | single ports localValid received nextSent xmss =>
      have increment := (single_cursor_increment additions (by omega) ports localValid).2.2
      rw [received] at increment
      have cap : (ports.send 1 ⟨2,by omega⟩).toNat < 2^64 := (ports.send 1 ⟨2,by omega⟩).toBitVec.isLt
      have smaller : 2^64-(ports.send 1 ⟨2,by omega⟩).toNat < budget := by omega
      have nextTag := sent_constant single ports localValid ⟨1,by decide⟩ ⟨0,by omega⟩ cursorTag rfl
      exact .single ports localValid message received xmss (ih _ smaller _ rfl nextSent nextTag)
    | child ports localValid received nextSent proof =>
      have proper := child_cursor_proper additions (by omega) ports localValid
      dsimp only at proper
      rw [received] at proper
      have cap : (ports.send 0 ⟨2,by omega⟩).toNat < 2^64 := (ports.send 0 ⟨2,by omega⟩).toBitVec.isLt
      have smaller : 2^64-(ports.send 0 ⟨2,by omega⟩).toNat < budget := by omega
      have nextTag := sent_constant child ports localValid ⟨0,by decide⟩ ⟨0,by omega⟩ cursorTag rfl
      exact .child ports localValid message received proof (ih _ smaller _ rfl nextSent nextTag)

/-- The extracted walk partitions exactly the remaining suffix of the actual
public row list. In particular, a singleton cannot run beyond its end even
though that comparison is not repeated inside the singleton component. -/
theorem CursorWalk.partition {source : CheckedProgram}
    {trace : AbstractPermCS.Trace source.toConcrete.toAbstract}
    {input : Message source.data.config.bus_words}
    (walk : CursorWalk trace input) (additions : CertifiedAdditions)
    (width : 9 ≤ source.data.config.bus_words) (rows : List Row)
    (total : (input ⟨1,by omega⟩).toNat = rows.length) :
    (input ⟨2,by omega⟩).toNat ≤ rows.length ∧
      ∃ parts, Partition rows.length (rows.drop (input ⟨2,by omega⟩).toNat) parts := by
  induction walk with
  | done ports localValid message received =>
    have closed := done_closed (by omega) ports localValid
    rw [received] at closed
    have finish : (message ⟨2,by omega⟩).toNat = rows.length := by
      rw [← closed.2.1,total]
    refine ⟨by omega,[],?_⟩
    rw [finish]
    exact done_partition rows
  | single ports localValid message received xmss rest ih =>
    have preserved := single_preserves width ports localValid ⟨1,by decide⟩ (by decide)
    have count : (ports.send 1 ⟨1,by omega⟩).toNat = rows.length := by
      rw [preserved,received,total]
    obtain ⟨nextBound,parts,partition⟩ := ih count
    have increment := (single_cursor_increment additions (by omega) ports localValid).2.2
    rw [received] at increment
    have inside : (message ⟨2,by omega⟩).toNat < rows.length := by omega
    refine ⟨by omega, [rows[(message ⟨2,by omega⟩).toNat]] :: parts, ?_⟩
    apply singleton_partition_step rows inside
    simpa only [increment] using partition
  | child ports localValid message received proof rest ih =>
    have preserved := (child_preserves_total (by omega) ports localValid).1
    have count : (ports.send 0 ⟨1,by omega⟩).toNat = rows.length := by
      rw [preserved,received,total]
    obtain ⟨_,parts,partition⟩ := ih count
    have proper := child_cursor_proper additions (by omega) ports localValid
    dsimp only at proper
    rw [received,total] at proper
    have ordered : (message ⟨2,by omega⟩).toNat ≤ (ports.send 0 ⟨2,by omega⟩).toNat := by omega
    refine ⟨by omega, (rows.drop (message ⟨2,by omega⟩).toNat).take
      ((ports.send 0 ⟨2,by omega⟩).toNat-(message ⟨2,by omega⟩).toNat) :: parts, ?_⟩
    exact child_partition_step rows ordered proper.2.1 proper.2.2.1 proper.2.2.2 partition

end RCSModel.Recursive.Components
