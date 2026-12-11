module

public import RCSModel.Recursive.ComponentsHeaderOpening
public import RCSModel.Recursive.ComponentsHeaderTransition

/-! From a real public child's initial zero state, the HASH bus reaches
a root terminal through regular 17-word sponge transitions. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

theorem header_path_child {source : CheckedProgram} {fits : 52 ≤ source.data.config.bus_words}
    {trace : AbstractPermCS.Trace source.toConcrete.toAbstract} {a b}
    (path : Relation.ReflTransGen (HeaderTransition fits trace) a b) :
    b ⟨1,by omega⟩ = a ⟨1,by omega⟩ := by
  induction path with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨_,_,_,child,_⟩ := h
    exact child.trans ih

theorem header_digest_path {source} (r : CertifiedHeaderRoot source) (c : CertifiedHeaderBlock source)
    (sponges : CertifiedSponges source) (callees : ChainCallees source) (fits : 52 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace) (closed : statement.publicReceive=0)
    {initial : Message source.data.config.bus_words} (origin : TraceSentAt trace 37 initial)
    (tag : initial ⟨0,by omega⟩ = headerHashTag.toUInt64) :
    ∃ terminal announce, TraceReceived trace terminal ∧ TraceSentAt trace 37 announce ∧
      Relation.ReflTransGen (HeaderTransition fits trace) initial terminal ∧
      terminal ⟨1,by omega⟩ = initial ⟨1,by omega⟩ ∧
      terminal ⟨2,by omega⟩ = 1 ∧ announce ⟨0,by omega⟩ = headerDigestTag.toUInt64 ∧
      announce ⟨1,by omega⟩ = initial ⟨1,by omega⟩ ∧
      ∀ i : Fin 4, announce ⟨4+i.val,by omega⟩ = terminal ⟨4+i.val,by omega⟩ := by
  obtain ⟨o,rootSource,equal⟩ := origin
  obtain ⟨id,v,k,which,slot,path⟩ := header_hash_reaches_root c (by omega) trace valid closed
    o.1 (by omega) o.2.1 o.2.2 ((congrFun equal _).trans tag)
  have semantic : Relation.ReflTransGen (HeaderTransition fits trace) o.message
      ((trace.ports id v).receive k) := by
    apply Relation.ReflTransGen.mono (r := fun a b ↦ ∃ j,
      (trace.ports c.index j).receive c.inputPort = a ∧ (trace.ports c.index j).send c.outputPort = b) ?_ _ _ path
    rintro a b ⟨j,rfl,rfl⟩
    exact header_transition_of_visit c sponges callees fits trace valid closed j
  rw [equal] at semantic
  have sourceRow : source.data.components[id.val]? = some (.r1cs r.source.component) := by
    simpa only [which] using r.source.identity
  have identity : source.toConcrete.toAbstract id = (r.source.component.toConcrete source.data.config.bus_words).toAbstract := by
    unfold Program.toAbstract
    rw [source.component_eq id r.source.component sourceRow]
  let p := AbstractPermCS.Component.castPorts identity (trace.ports id v)
  have hp := AbstractPermCS.Component.castPorts_relation identity _ (valid.1 id v)
  let final : Fin r.source.component.receives.size := ⟨2,r.receives⟩
  let digest : Fin r.source.component.sends.size := ⟨349,by have := r.sends; omega⟩
  have pos : Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) k = final := Fin.ext slot
  have raw := AbstractPermCS.Component.castPorts_receive identity (trace.ports id v) k
  rw [pos] at raw
  have endpoint : p.receive final = (trace.ports id v).receive k := raw
  rw [← endpoint] at semantic
  obtain ⟨_,flag,_,kind,_,owner,words⟩ := header_root_final r.shape (by omega) p hp
  have child := header_path_child semantic
  exact ⟨p.receive final,p.send digest,⟨id,v,k,endpoint.symm⟩,⟨⟨id,v,Fin.cast
    (congrArg AbstractPermCS.Component.n_send identity).symm digest⟩,which,rfl⟩,semantic,child,
    flag,kind,owner.trans child,words⟩

/-- Starting with a child's actual public data, its zero-state header HASH
passes through complete Keccak rate blocks. The reached four-word digest is
used in a transcript-opening permutation for that child's ordinal. -/
theorem public_header_path {source} (r : CertifiedHeaderRoot source) (c : CertifiedHeaderBlock source)
    (seed : CertifiedHeaderSeed source) (sponges : CertifiedSponges source) (callees : ChainCallees source)
    (fits : 52 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace) (closed : statement.publicReceive=0)
    {child : Message source.data.config.bus_words} (actual : TraceSent trace child)
    (tag : child ⟨0,by omega⟩ = childPublicTag.toUInt64) :
    ∃ (initial terminal key call : Message source.data.config.bus_words) (state : LeanVM.Semantics.KeccakState),
      initial ⟨3,by omega⟩ = headerBegin.toUInt64 ∧ (∀ i : Fin 25, initial ⟨4+i.val,by omega⟩ = 0) ∧
      Relation.ReflTransGen (HeaderTransition fits trace) initial terminal ∧ TraceReceived trace terminal ∧
      terminal ⟨1,by omega⟩ = child ⟨1,by omega⟩ ∧ terminal ⟨2,by omega⟩ = 1 ∧
      TraceReceived trace key ∧ TraceSent trace call ∧
      key ⟨1,by omega⟩ = child ⟨1,by omega⟩ ∧
      (∀ i : Fin 4, state[i.val] = key ⟨2+i.val,by omega⟩) ∧
      (∀ i : Fin 4, state[4+i.val] = terminal ⟨4+i.val,by omega⟩) ∧
      (∀ i : Fin 17, state[8+i.val] = 0) ∧
      ∀ i : Fin 25, call ⟨27+i.val,by omega⟩ = (LeanVM.Semantics.keccakF1600 state)[i.val] := by
  obtain ⟨initial,_,_,_,_,origin,_,_,_,initTag,initId,begin,empty,_⟩ :=
    child_header_opening r seed sponges callees fits trace valid closed actual tag
  obtain ⟨terminal,announce,received,sent,path,terminalId,flag,digestTag,announceId,digestWords⟩ :=
    header_digest_path r c sponges callees fits trace valid closed origin initTag
  obtain ⟨p,hp,matched,outputs,inputs⟩ := receiver_visit_of_send seed.source ⟨1,seed.receives⟩
    seed.digestBus (by omega) trace valid closed sent.sent digestTag
  have rc := seed.receives
  let out : Fin seed.source.component.sends.size := ⟨0,seed.sends⟩
  let key : Fin seed.source.component.receives.size := ⟨0,by omega⟩
  obtain ⟨callTag,callId,_,_,_,_,_,_⟩ := seed.shape
  have perm := keccakCall_of_send sponges callees trace valid closed fits (p.send out) (outputs out).sent
    (sent_constant seed.source.component p hp out _ 0 callTag) (sent_constant seed.source.component p hp out _ 19 callId)
  obtain ⟨state,keyWords,digest,padding,result⟩ := header_seed_lanes seed.shape fits p hp perm
  have ord := header_seed_ordinal seed.shape (by omega) p hp
  refine ⟨initial,terminal,p.receive key,p.send out,state,begin,empty,path,received,terminalId.trans initId,
    flag,inputs _,(outputs _).sent,ord.trans ((congrFun matched _).trans (announceId.trans initId)),
    keyWords,?_,padding,result⟩
  intro i
  exact (digest i).trans ((congrFun matched _).trans (digestWords i))

end RCSModel.Recursive.Components
