module

public import RCSModel.XMSS.WotsMessageHeader
public import RCSModel.XMSS.ChainWalk

/-! At the first WOTS block, the digest is the pinned hash of this public
message under the supplied leaf index and the actual advised randomizer. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components
open LeanVM.Protocol.KeccakHash

structure WotsStart (fits : 52 ≤ bus) (entry block : Message bus) (key : LeanXmss.LeafIndex)
    (message : HashSig.Message) : Prop where
  tag : block ⟨0,by omega⟩=0
  target : block ⟨1,by omega⟩=9
  token : (block ⟨2,by omega⟩).toNat=32*(entry ⟨2,by omega⟩).toNat
  parameter : messageDigestAt block 3 (by omega) = messageDigestAt entry 3 (by omega)
  keyIndex : block ⟨5,by omega⟩=entry ⟨5,by omega⟩
  digest : ∃ randomizer : HashSig.Digest, messageDigestAt block 6 (by omega) =
    LeanXmss.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600
      (messageDigestAt entry 3 (by omega)) key message randomizer
  checksum : block ⟨8,by omega⟩=0
  pending : block ⟨9,by omega⟩=0
  leaf : messageDigestAt block 10 (by omega)=messageDigestAt entry 10 (by omega)

theorem trace_wotsStart {source : CheckedProgram} (cert : CertifiedSubset source)
    (callees : ChainCallees source) (routing : WotsCallees source)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive=0) (fits : 52 ≤ source.data.config.bus_words)
    (entry : Message source.data.config.bus_words) (sent : TraceSent trace entry)
    (tag : entry ⟨0,by omega⟩=0) (target : entry ⟨1,by omega⟩=8)
    (key : LeanXmss.LeafIndex) (keyIn : (entry ⟨5,by omega⟩).toNat=key.val)
    (message : HashSig.Message) (encoded : message.bytes.toList =
      [entry ⟨6,by omega⟩,entry ⟨7,by omega⟩,entry ⟨8,by omega⟩,entry ⟨9,by omega⟩].flatMap wordBytes) :
    ∃ block, TraceSent trace block ∧ WotsStart fits entry block key message := by
  have descriptor (i : Fin source.toConcrete.n_components) (id : i.val=8) :=
    abstract_component_eq source i wotsEntry (by simpa only [id] using cert.wotsEntry.identity)
  obtain ⟨vis,ok,incoming,psent⟩ := called_of_send trace valid boundary (by omega) 8 _ (by change 0<1; decide)
    routing.entry descriptor entry sent tag target
  let p : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1 := vis
  have receipt : p.receive 0=entry := incoming
  rw [← receipt] at keyIn encoded ⊢
  have spongeDesc (i : Fin source.toConcrete.n_components) (id : i.val=17) :=
    abstract_component_eq source i spongeShort (by simpa only [id] using cert.sponges.short)
  obtain ⟨sv,sat,child,ssent⟩ := called_of_send trace valid boundary (by omega) 17 _ (by change 0<1; decide)
    callees.short spongeDesc (p.send 0) (psent (0 : Fin 2))
    (sent_constant wotsEntry p ok (0 : Fin 2) ⟨0,by omega⟩ 0 (by simp [wotsEntry,Array.getD]))
    (sent_constant wotsEntry p ok (0 : Fin 2) ⟨1,by omega⟩ 17 (by simp [wotsEntry,Array.getD]))
  let s : AbstractPermCS.Ports (Message source.data.config.bus_words) 1 1 := sv
  have shortReceipt : s.receive 0=p.send 0 := child
  have hashTarget := spongeShort_target (by omega) s sat
  have keccak := keccakCall_of_send cert.sponges callees trace valid boundary fits _
    (ssent (0 : Fin 1)) hashTarget.1 hashTarget.2
  have args : (fun j : Fin 9 ↦ s.receive 0 ⟨2+j.val,by omega⟩) =
      msgShortArgs (p.receive 0 ⟨3,by omega⟩) (p.receive 0 ⟨4,by omega⟩) (msgHeader (BitVec.ofNat 32 key.val))
        (p.receive 0 ⟨6,by omega⟩) (p.receive 0 ⟨7,by omega⟩) (p.receive 0 ⟨8,by omega⟩)
        (p.receive 0 ⟨9,by omega⟩) (p.send 0 ⟨9,by omega⟩) (p.send 0 ⟨10,by omega⟩) := by
    rw [shortReceipt]
    funext j
    fin_cases j <;> simp [msgShortArgs,List.getD] <;> first
      | exact wotsEntry_messageHeader (by omega) p ok key keyIn
      | apply sent_received_same wotsEntry p ok (0 : Fin 2) (0 : Fin 1); simp [wotsEntry,Array.getD]
  have hashed := spongeShort_message fits s sat keccak _ _ _ _ _ _ _ _ key message encoded args
  have link := wotsEntry_digest_link (by omega) p ok
  rw [shortReceipt,link.1,link.2] at hashed
  have zero := wotsEntry_initial_values (by omega) p ok
  refine ⟨p.send 1,psent (1 : Fin 2),⟨?_,?_,wotsEntry_stateToken (by omega) p ok,?_,?_,⟨_,hashed⟩,zero.1,zero.2,?_⟩⟩
  · exact sent_constant wotsEntry p ok (1 : Fin 2) ⟨0,by omega⟩ 0 (by simp [wotsEntry,Array.getD])
  · exact sent_constant wotsEntry p ok (1 : Fin 2) ⟨1,by omega⟩ 9 (by simp [wotsEntry,Array.getD])
  · apply congrArg₂ (fun (hi lo : UInt64) ↦ hi.toBitVec ++ lo.toBitVec) <;>
      apply sent_received_same wotsEntry p ok (1 : Fin 2) (0 : Fin 1) <;> simp [wotsEntry,Array.getD]
  · apply sent_received_same wotsEntry p ok (1 : Fin 2) (0 : Fin 1) <;> simp [wotsEntry,Array.getD]
  · apply congrArg₂ (fun (hi lo : UInt64) ↦ hi.toBitVec ++ lo.toBitVec) <;>
      apply sent_received_same wotsEntry p ok (1 : Fin 2) (0 : Fin 1) <;> simp [wotsEntry,Array.getD]

end RCSModel.XMSS.Production
end
