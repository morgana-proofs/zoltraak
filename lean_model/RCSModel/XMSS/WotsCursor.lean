module

public import RCSModel.XMSS.WotsChecksum
public import RCSModel.XMSS.WotsStart

/-! An actual WOTS visit carries the original public parameter, key index
and promised leaf. Its token, remaining digest and checksum identify its
position among the eight blocks. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

structure WotsCursor (width : 27 ≤ bus) (entry m : Message bus) (key : LeanXmss.LeafIndex)
    (digest : HashSig.Digest) (active : Fin 8) : Prop where
  token : (m ⟨2,by omega⟩).toNat = 32*(entry ⟨2,by omega⟩).toNat+active.val
  pp : messageDigestAt m 3 (by omega) = messageDigestAt entry 3 (by omega)
  index : (m ⟨5,by omega⟩).toNat=key.val
  shifted : messageDigestAt m 6 (by omega) = digest >>> (2*blockStart active)
  checksum : (m ⟨8,by omega⟩).toNat = checksumPrefix digest (blockStart active)
  leaf : messageDigestAt m 10 (by omega)=messageDigestAt entry 10 (by omega)

structure WotsVisit {source : CheckedProgram} (cert : CertifiedSubset source)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract) (fits : 52 ≤ source.data.config.bus_words)
    (entry : Message source.data.config.bus_words) (key : LeanXmss.LeafIndex)
    (digest : HashSig.Digest) (active : Fin 8) where
  ports : WotsPorts cert.lookups source.data.config.bus_words
  digits : UInt64
  rule : WotsBlockRule cert.lookups (by omega) ports active digits
  sent : ∀ slot, TraceSent trace (ports.send slot)
  cursor : WotsCursor (by omega) entry (wotsInput cert.lookups ports) key digest active

theorem fetchWotsVisit {source : CheckedProgram} (cert : CertifiedSubset source) (routing : WotsCallees source)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive=0) (fits : 52 ≤ source.data.config.bus_words)
    {entry m : Message source.data.config.bus_words} {key : LeanXmss.LeafIndex} {digest : HashSig.Digest} {a : Fin 8}
    (sent : TraceSent trace m) (tag : m ⟨0,by omega⟩=0) (target : m ⟨1,by omega⟩=9)
    (cursor : WotsCursor (by omega) entry m key digest a) :
    Nonempty {v : WotsVisit cert trace fits entry key digest a // wotsInput cert.lookups v.ports=m} := by
  let l := cert.lookups
  have descriptor (i : Fin source.toConcrete.n_components) (id : i.val=9) :=
    abstract_component_eq source i l.decoder.source.component (by simpa only [id] using l.decoder.source.identity)
  have first : 0<l.decoder.source.component.receives.size := by rw [l.receipt]; decide
  obtain ⟨vis,ok,rcv,psent⟩ := called_of_send trace valid boundary (by omega) 9 _ first
    routing.block descriptor m sent tag target
  let p : WotsPorts l source.data.config.bus_words := vis
  have same : wotsInput l p=m := rcv
  obtain ⟨found,digits,rule⟩ := wotsBlock_sound l cert.routing cert.direct (by omega) p ok
  have index := rule.tokenIndex
  rw [same,cursor.token] at index
  have id : found=a := Fin.ext (by omega)
  subst found
  rw [← same] at cursor
  exact ⟨⟨⟨p,digits,rule,psent,cursor⟩,same⟩⟩

private theorem starts_next : ∀ a : Fin 7, blockStart a.castSucc+blockCount a.castSucc = blockStart a.succ := by decide

theorem WotsVisit.next {source : CheckedProgram} {cert : CertifiedSubset source}
    {trace : AbstractPermCS.Trace source.toConcrete.toAbstract} {fits : 52 ≤ source.data.config.bus_words}
    {entry : Message source.data.config.bus_words} {key : LeanXmss.LeafIndex} {digest : HashSig.Digest} {a : Fin 7}
    (v : WotsVisit cert trace fits entry key digest a.castSucc) :
    WotsCursor (by omega) entry (wotsNext cert.lookups v.ports) key digest a.succ := by
  have token := v.rule.nextToken
  rw [v.cursor.token] at token
  have shifted := v.rule.nextDigest (by omega) digest v.cursor.shifted
  have checksum := v.rule.nextChecksum (by omega) digest v.cursor.shifted v.cursor.checksum
  rw [starts_next] at shifted checksum
  refine ⟨by simpa [Nat.add_assoc] using token,?_,(congrArg UInt64.toNat v.rule.context).trans v.cursor.index,
    shifted,checksum,?_⟩
  · exact (congrArg₂ (fun (hi lo : UInt64) ↦ hi.toBitVec ++ lo.toBitVec)
      (v.rule.parameters 1).2.2 (v.rule.parameters 0).2.2).trans v.cursor.pp
  · exact (congrArg₂ (fun (hi lo : UInt64) ↦ hi.toBitVec ++ lo.toBitVec)
      v.rule.returnedLeaf.2 v.rule.returnedLeaf.1).trans v.cursor.leaf

end RCSModel.XMSS.Production
end
