module

public import RCSModel.Recursive.ComponentsFoldCursor
public import RCSModel.Recursive.ComponentsFoldRecordExecution

/-! The concrete aggregate cursor goes through 15 authenticated records per
child. Their state is threaded without gaps and their event order matches
the standalone inherited/fresh tensor and inherited/round Keccak records. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

def ChildRecordTrace {source} (run : FoldCursorExecution source) (a b : Message source.data.config.bus_words) : Prop :=
  let w := run.width
  ∃ calls : Fin 15 → Message source.data.config.bus_words,
    (b ⟨1,by omega⟩).toNat = (a ⟨1,by omega⟩).toNat+1 ∧
    (∀ j : Fin 19, calls 0 ⟨92+j.val,by omega⟩=a ⟨88+j.val,by omega⟩ ∧
      b ⟨88+j.val,by omega⟩=calls 14 ⟨111+j.val,by omega⟩) ∧
    (∀ (i : Fin 14) (j : Fin 19), calls i.succ ⟨92+j.val,by omega⟩=calls i.castSucc ⟨111+j.val,by omega⟩) ∧
    (∀ j : Fin 86, b ⟨2+j.val,by omega⟩=a ⟨2+j.val,by omega⟩) ∧
    ∀ i : Fin 15, calls i ⟨2,by omega⟩=a ⟨1,by omega⟩ ∧ calls i ⟨3,by omega⟩=i.val.toUInt64 ∧
      calls i ⟨4,by omega⟩=(25+min i.val 3).toUInt64 ∧ calls i ⟨5,by omega⟩=(if i.val<2 then 1 else 0 : Nat).toUInt64 ∧
      (∀ j : Fin 86, calls i ⟨6+j.val,by omega⟩=a ⟨2+j.val,by omega⟩) ∧
      ∃ record, TraceSent run.trace record ∧ MatchedRecord w (calls i) record ∧ RecordUpdate w (calls i) record

theorem child_record_trace {source} {run : FoldCursorExecution source} (c : CertifiedFoldRecord source)
    (sponges : CertifiedSponges source) (callees : ChainCallees source) (closed : run.statement.publicReceive=0)
    {a b} (step : FoldCursorStep run a b) : ChildRecordTrace run a b := by
  have inc := step.index
  obtain ⟨p,ok,rfl,rfl,sent⟩ := step
  obtain ⟨kinds,point,persist,ends,links⟩ := fold_child_records run.child run.width p ok
  refine ⟨fun i : Fin 15 ↦ p.send ⟨i.val,by rw [run.child.sends]; omega⟩,inc,ends,links,persist,?_⟩
  intro i
  obtain ⟨zero,id,index,serial,kind,tensor⟩ := kinds i
  exact ⟨index,serial,kind,tensor,point i,fold_record_executes c sponges callees run.width run.trace run.valid
    closed _ (sent _).sent zero id⟩

/-- Specialize the path proof to the pinned recursive application's public
boundary. Its public input consists of one entry call and the signer ROM,
which excludes external fold-cursor and activation-helper messages. -/
def FoldCursorExecution.ofAggregate {text} (app : BoundApplication text aggregatePin)
    (statement : RecursiveStatement aggregatePin.tensorDimension)
    (root : CertifiedFoldRoot app.binding.parsed) (seed : FoldSeedPorts root.root.component root.sends root.receives)
    (child : CertifiedFoldChild app.binding.parsed) (inputs : CertifiedMaskInputs app.binding.parsed)
    (callers : CertifiedCallers app.binding.parsed) (width : 130 ≤ app.binding.parsed.data.config.bus_words)
    (trace : AbstractPermCS.Trace app.binding.program.toAbstract)
    (valid : AbstractPermCS.Satisfies app.binding.program.toAbstract (app.publicBoundary statement) trace) :
    FoldCursorExecution app.binding.parsed where
  root := root
  seed := seed
  child := child
  inputs := inputs
  callers := callers
  width := width
  statement := app.publicBoundary statement
  trace := trace
  valid := valid
  noAxis := RecursiveStatement.noPublicCall statement (by omega) _ _ (by decide) _
  noCoordinate := RecursiveStatement.noPublicCall statement (by omega) _ _ (by decide) _
  privateCursor := RecursiveStatement.noPublicTag statement (by omega) _ _ _ (by decide) (by decide)

theorem fold_records_reach_terminal {source} (run : FoldCursorExecution source) (c : CertifiedFoldRecord source)
    (sponges : CertifiedSponges source) (callees : ChainCallees source) (closed : run.statement.publicReceive=0)
    (m : Message source.data.config.bus_words) (received : TraceReceived run.trace m)
    (tag : m ⟨0,by have := run.width; omega⟩=foldCursorTag.toUInt64) :
    ∃ start, TraceSentAt run.trace 22 start ∧ start ⟨1,by have := run.width; omega⟩ = 0 ∧
      Relation.ReflTransGen (ChildRecordTrace run) start m := by
  obtain ⟨start,sent,zero,path⟩ := fold_cursor_predecessors run m received tag
  exact ⟨start,sent,zero,Relation.ReflTransGen.mono (fun _ _ h ↦ child_record_trace c sponges callees closed h) _ _ path⟩

end RCSModel.Recursive.Components
