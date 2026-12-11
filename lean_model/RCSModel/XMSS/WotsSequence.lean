module

public import RCSModel.XMSS.WotsCursor

/-! Collect the eight actual WOTS block visits in call order. Their terminal
receipt proves the checksum of the original digest, not just a frame-local
equation about the final counter. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

structure WotsSequence {source : CheckedProgram} (cert : CertifiedSubset source)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract) (fits : 52 ≤ source.data.config.bus_words)
    (entry first : Message source.data.config.bus_words) (key : LeanXmss.LeafIndex) (digest : HashSig.Digest) where
  visits : (a : Fin 8) → WotsVisit cert trace fits entry key digest a
  start : wotsInput cert.lookups (visits 0).ports = first
  link : ∀ i : Fin 7, wotsInput cert.lookups (visits i.succ).ports = wotsNext cert.lookups (visits i.castSucc).ports
  terminal : AbstractPermCS.Ports (Message source.data.config.bus_words) 0 2
  terminalRule : (wotsDone.toConcrete source.data.config.bus_words).toAbstract.relation terminal
  finish : terminal.receive 0 = wotsNext cert.lookups (visits 7).ports

theorem WotsSequence.validDigest {source : CheckedProgram} {cert : CertifiedSubset source}
    {trace : AbstractPermCS.Trace source.toConcrete.toAbstract} {fits : 52 ≤ source.data.config.bus_words}
    {entry first : Message source.data.config.bus_words} {key : LeanXmss.LeafIndex} {digest : HashSig.Digest}
    (s : WotsSequence cert trace fits entry first key digest) : LeanXmss.Codeword.Valid digest := by
  let last := s.visits 7
  have sum := last.rule.nextChecksum (by omega) digest last.cursor.shifted last.cursor.checksum
  have total := terminal_checksum (by omega) s.terminal s.terminalRule
  rw [s.finish] at total
  apply full_checksum digest
  exact sum.symm.trans total

theorem trace_wotsSequence {source : CheckedProgram} (cert : CertifiedSubset source)
    (routing : WotsCallees source) (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive=0) (fits : 52 ≤ source.data.config.bus_words)
    {entry first : Message source.data.config.bus_words} (sent : TraceSent trace first)
    (key : LeanXmss.LeafIndex) (keyIn : (entry ⟨5,by omega⟩).toNat=key.val)
    (message : HashSig.Message) (start : WotsStart fits entry first key message) :
    ∃ randomizer : HashSig.Digest, Nonempty (WotsSequence cert trace fits entry first key
      (LeanXmss.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600
        (messageDigestAt entry 3 (by omega)) key message randomizer)) := by
  obtain ⟨randomizer,messageHash⟩ := start.digest
  let digest := LeanXmss.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600
    (messageDigestAt entry 3 (by omega)) key message randomizer
  have initial : WotsCursor (by omega) entry first key digest 0 := by
    refine ⟨start.token,start.parameter,(congrArg UInt64.toNat start.keyIndex).trans keyIn,?_,?_,start.leaf⟩
    · simpa only [show 2*blockStart 0=0 by decide,BitVec.ushiftRight_zero] using messageHash
    · rw [start.checksum]
      rfl
  let beginView := Classical.choice (fetchWotsVisit cert routing trace valid boundary fits sent start.tag start.target initial)
  let nextView (a : Fin 7) (v : WotsVisit cert trace fits entry key digest a.castSucc) :=
    Classical.choice (fetchWotsVisit cert routing trace valid boundary fits (v.sent _) (v.rule.callTags _)
      (v.rule.targets.2.1.trans (by
        change (if a.val=7 then 10 else 9 : UInt64)=9
        rw [ite_eq_right (by omega)])) v.next)
  let visits : (a : Fin 8) → WotsVisit cert trace fits entry key digest a :=
    Fin.induction (motive := fun a ↦ WotsVisit cert trace fits entry key digest a) beginView.val
      (fun a v ↦ (nextView a v).val)
  let last := visits 7
  have descriptor (i : Fin source.toConcrete.n_components) (id : i.val=10) :=
    abstract_component_eq source i wotsDone (by simpa only [id] using cert.wotsTerminal.identity)
  obtain ⟨p,terminal,matched,_⟩ := called_of_send trace valid boundary (by omega) 10 _ (by change 0<2; decide)
    routing.done descriptor (wotsNext cert.lookups last.ports) (last.sent _) (last.rule.callTags _)
    (last.rule.targets.2.1.trans (by decide : successorTable 7=10))
  refine ⟨randomizer,⟨⟨visits,beginView.property,?_,p,terminal,matched⟩⟩⟩
  intro i
  exact (nextView i (visits i.castSucc)).property

end RCSModel.XMSS.Production
end
