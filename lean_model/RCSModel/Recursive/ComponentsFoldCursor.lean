module

public import RCSModel.Recursive.ComponentsFoldChild

/-! Recover every terminal child cursor by following genuinely matched
receipts backwards. Its bounded integer index decreases at each predecessor,
so disconnected PermCS cycles cannot supply an independent initial state. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

structure FoldCursorExecution (source : CheckedProgram) where
  root : CertifiedFoldRoot source
  seed : FoldSeedPorts root.root.component root.sends root.receives
  child : CertifiedFoldChild source
  inputs : CertifiedMaskInputs source
  callers : CertifiedCallers source
  width : 130 ≤ source.data.config.bus_words
  statement : AbstractPermCS.Statement (Message source.data.config.bus_words)
  trace : AbstractPermCS.Trace source.toConcrete.toAbstract
  valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace
  noAxis : NoPublicCall (by have := width; omega) statement 79
  noCoordinate : NoPublicCall (by have := width; omega) statement 81
  privateCursor : ∀ m ∈ statement.publicSend, m ⟨0,by have := width; omega⟩ ≠ foldCursorTag.toUInt64

private theorem sender_visit {source : CheckedProgram} (run : FoldCursorExecution source)
    {key : Nat} (src : SourceComponent source key) (target : Fin src.component.sends.size)
    (id : Fin source.toConcrete.n_components) (visit : Fin (run.trace.n_cmp_inst id))
    (slot : Fin (source.toConcrete.toAbstract id).n_send) (position : id.val=key ∧ slot.val=target.val) :
    ∃ p : AbstractPermCS.Ports (Message source.data.config.bus_words) src.component.sends.size src.component.receives.size,
      (src.component.toConcrete source.data.config.bus_words).toAbstract.relation p ∧
      p.send target = (run.trace.ports id visit).send slot ∧
      (∀ k, TraceSentAt run.trace key (p.send k)) ∧ ∀ k, TraceReceived run.trace (p.receive k) := by
  have eq : source.data.components[id.val]? = some (.r1cs src.component) := by simpa only [position.1] using src.identity
  have ident : source.toConcrete.toAbstract id = (src.component.toConcrete source.data.config.bus_words).toAbstract := by
    unfold Program.toAbstract
    rw [source.component_eq id src.component eq]
  let p := AbstractPermCS.Component.castPorts ident (run.trace.ports id visit)
  have actual := AbstractPermCS.Component.castPorts_send ident (run.trace.ports id visit) slot
  have sl : Fin.cast (congrArg AbstractPermCS.Component.n_send ident) slot = target := Fin.ext position.2
  rw [sl] at actual
  refine ⟨p,AbstractPermCS.Component.castPorts_relation ident _ (run.valid.1 id visit),actual,?_,?_⟩
  · intro k
    exact ⟨⟨id,visit,Fin.cast (congrArg AbstractPermCS.Component.n_send ident).symm k⟩,position.1,rfl⟩
  · intro k
    exact ⟨id,visit,Fin.cast (congrArg AbstractPermCS.Component.n_receive ident).symm k,rfl⟩

/-- A recovered step retains all emitted requests, allowing later proofs to
authenticate each of its fifteen record calls in the same trace. -/
def FoldCursorStep {source} (run : FoldCursorExecution source)
    (a b : Message source.data.config.bus_words) : Prop :=
  let c := run.child
  ∃ p : AbstractPermCS.Ports (Message source.data.config.bus_words) c.child.component.sends.size c.child.component.receives.size,
    (c.child.component.toConcrete source.data.config.bus_words).toAbstract.relation p ∧
    p.receive ⟨0,by rw [c.receives]; decide⟩ = a ∧ p.send ⟨15,by rw [c.sends]; decide⟩ = b ∧
    ∀ k, TraceSentAt run.trace 23 (p.send k)

theorem fold_cursor_predecessors {source} (run : FoldCursorExecution source) (m : Message source.data.config.bus_words)
    (received : TraceReceived run.trace m) (tag : m ⟨0,by have := run.width; omega⟩ = foldCursorTag.toUInt64) :
    ∃ start, TraceSentAt run.trace 22 start ∧ start ⟨1,by have := run.width; omega⟩ = 0 ∧
      Relation.ReflTransGen (FoldCursorStep run) start m := by
  have width := run.width
  obtain ⟨consumer,step,input,atMessage⟩ := received
  rcases sender_of_receive run.trace run.valid consumer step input with publicSource | ⟨id,v,slot,same⟩
  · exact False.elim (run.privateCursor m (atMessage ▸ publicSource) tag)
  · have actual := same.trans atMessage
    have whereFrom := run.child.producers.allowed run.inputs run.callers (by decide) (by omega)
      run.noAxis run.noCoordinate run.trace run.valid id v slot ((congrFun actual _).trans tag)
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at whereFrom
    rcases whereFrom with root | child
    · let s : Fin run.root.root.component.sends.size := ⟨2,by have := run.root.sends; omega⟩
      obtain ⟨p,ok,atPort,sent,_⟩ := sender_visit run run.root.root s id v slot root
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,zero,_⟩ := run.seed
      have eq := atPort.trans actual
      have pos := sent_constant run.root.root.component p ok s (⟨1,by omega⟩ : Fin source.data.config.bus_words) 0 zero
      exact ⟨m,eq ▸ sent s,(congrFun eq _).symm.trans pos,.refl⟩
    · let c := run.child
      let out : Fin c.child.component.sends.size := ⟨15,by rw [c.sends]; decide⟩
      let prev : Fin c.child.component.receives.size := ⟨0,by rw [c.receives]; decide⟩
      obtain ⟨p,ok,atPort,sent,receipts⟩ := sender_visit run c.child out id v slot child
      have eq := atPort.trans actual
      have earlier := fold_child_increments c (by omega) p ok
      change (p.send out _).toNat = (p.receive prev _).toNat+1 at earlier
      rw [eq] at earlier
      have prevTag := received_constant c.child.component p ok prev (⟨0,by omega⟩ : Fin source.data.config.bus_words)
        foldCursorTag c.shape.1
      obtain ⟨start,origin,zero,path⟩ := fold_cursor_predecessors run (p.receive prev) (receipts prev) prevTag
      exact ⟨start,origin,zero,path.tail ⟨p,ok,rfl,eq,sent⟩⟩
termination_by (m ⟨1,by have := run.width; omega⟩).toNat
decreasing_by
  have matched := congrArg (fun m : Message source.data.config.bus_words ↦ (m ⟨1,by omega⟩).toNat) eq
  dsimp only [prev] at earlier matched ⊢
  omega

theorem FoldCursorStep.index {source} {run : FoldCursorExecution source} {a b} (h : FoldCursorStep run a b) :
    (b ⟨1,by have := run.width; omega⟩).toNat = (a ⟨1,by have := run.width; omega⟩).toNat+1 := by
  obtain ⟨p,ok,rfl,rfl,_⟩ := h
  exact fold_child_increments run.child (by have := run.width; omega) p ok

/-- Each ordinal below the terminal count appears at an actual child between
the recovered root seed and the terminal receipt. -/
theorem fold_cursor_covers {source} {run : FoldCursorExecution source} {a b}
    (path : Relation.ReflTransGen (FoldCursorStep run) a b) (k : Nat)
    (lo : (a ⟨1,by have := run.width; omega⟩).toNat ≤ k)
    (hi : k < (b ⟨1,by have := run.width; omega⟩).toNat) :
    ∃ before after, Relation.ReflTransGen (FoldCursorStep run) a before ∧ FoldCursorStep run before after ∧
      (before ⟨1,by have := run.width; omega⟩).toNat = k ∧ Relation.ReflTransGen (FoldCursorStep run) after b := by
  induction path with
  | refl => omega
  | @tail prev next path step ih =>
    have successor := step.index
    by_cases atEnd : (prev ⟨1,by have := run.width; omega⟩).toNat = k
    · exact ⟨prev,next,path,step,atEnd,.refl⟩
    · obtain ⟨u,v,first,middle,atIndex,rest⟩ := ih (by omega)
      exact ⟨u,v,first,middle,atIndex,rest.tail step⟩

end RCSModel.Recursive.Components
