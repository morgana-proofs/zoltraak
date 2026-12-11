module

public import RCSModel.Recursive.ComponentsHeaderSeed

/-! From one actual child PUBLIC emission, follow the root's HEADER into
the transcript-opening permutation of the same child. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production LeanVM.Semantics

theorem child_header_opening {source : CheckedProgram} (r : CertifiedHeaderRoot source)
    (seed : CertifiedHeaderSeed source) (sponges : CertifiedSponges source) (callees : ChainCallees source)
    (fits : 52 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive = 0) {child : Message source.data.config.bus_words}
    (sent : TraceSent trace child) (tag : child ⟨0,by omega⟩ = childPublicTag.toUInt64) :
    ∃ (initial terminal key call : Message source.data.config.bus_words) (state : KeccakState),
      TraceSentAt trace 37 initial ∧ TraceReceived trace terminal ∧ TraceReceived trace key ∧ TraceSent trace call ∧
      initial ⟨0,by omega⟩ = headerHashTag.toUInt64 ∧
      initial ⟨1,by omega⟩ = child ⟨1,by omega⟩ ∧ initial ⟨3,by omega⟩ = headerBegin.toUInt64 ∧
      (∀ i : Fin 25, initial ⟨4+i.val,by omega⟩ = 0) ∧
      terminal ⟨0,by omega⟩ = headerHashTag.toUInt64 ∧ terminal ⟨1,by omega⟩ = child ⟨1,by omega⟩ ∧
      terminal ⟨2,by omega⟩ = 1 ∧ key ⟨1,by omega⟩ = child ⟨1,by omega⟩ ∧
      (∀ i : Fin 4, state[i.val] = key ⟨2+i.val,by omega⟩) ∧
      (∀ i : Fin 4, state[4+i.val] = terminal ⟨4+i.val,by omega⟩) ∧
      (∀ i : Fin 17, state[8+i.val] = 0) ∧
      ∀ i : Fin 25, call ⟨27+i.val,by omega⟩ = (keccakF1600 state)[i.val] := by
  have nSend := r.sends
  have nRecv := r.receives
  obtain ⟨p,pValid,fromChild,pSent,pReceived⟩ :=
    receiver_visit_of_send r.source ⟨0,by omega⟩ seed.publicBus (by omega) trace valid boundary sent tag
  obtain ⟨initialTag,initialId,_,begin,empty⟩ := header_root_initial r.shape (by omega) p pValid
  obtain ⟨terminalTag,terminalFlag,_,announceTag,announceId,terminalId,digest⟩ :=
    header_root_final r.shape (by omega) p pValid
  obtain ⟨q,qValid,fromRoot,qSent,qReceived⟩ :=
    receiver_visit_of_send seed.source ⟨1,seed.receives⟩ seed.digestBus (by omega) trace valid boundary
      (pSent ⟨349,by omega⟩).sent announceTag
  have sc := seed.sends
  have rc := seed.receives
  let call : Fin seed.source.component.sends.size := ⟨0,sc⟩
  let key : Fin seed.source.component.receives.size := ⟨0,by omega⟩
  obtain ⟨callTag,callId,_,_,_,_,_,_⟩ := seed.shape
  have perm := keccakCall_of_send sponges callees trace valid boundary fits (q.send call) (qSent call).sent
    (sent_constant seed.source.component q qValid call _ 0 callTag)
    (sent_constant seed.source.component q qValid call _ 19 callId)
  obtain ⟨state,keys,digests,padding,outputs⟩ := header_seed_lanes seed.shape fits q qValid perm
  have keyId := header_seed_ordinal seed.shape (by omega) q qValid
  have publicId := announceId.trans (congrFun fromChild ⟨1,by omega⟩)
  refine ⟨p.send ⟨448,nSend⟩,p.receive ⟨2,nRecv⟩,q.receive key,q.send call,state,pSent _,pReceived _,
    qReceived _,(qSent _).sent,initialTag,initialId.trans (congrFun fromChild _),begin,empty,terminalTag,
    terminalId.symm.trans publicId,terminalFlag,keyId.trans ((congrFun fromRoot _).trans publicId),
    keys,?_,padding,outputs⟩
  intro i
  exact (digests i).trans ((congrFun fromRoot _).trans (digest i))

end RCSModel.Recursive.Components
