module

public import RCSModel.XMSS.ChainStepHash
public import RCSModel.XMSS.ChainReceipts
public import RCSModel.XMSS.Certificates

/-! Soundness of all four Winternitz chain components on the actual balanced
trace, including the zero-hash terminal. Repeated equal receipt messages are
permitted. The induction has at most three steps. -/
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

private theorem recover_step (parameter : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (chain : LeanXmss.ChainIndex) (pos : Fin 3) (d : HashSig.Digest) :
    LeanXmss.Verification.recoverChain (m := Id) LeanVM.Semantics.keccakF1600 parameter key chain pos.castSucc d =
      LeanXmss.Verification.recoverChain (m := Id) LeanVM.Semantics.keccakF1600 parameter key chain pos.succ
        (LeanXmss.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 parameter (.chain key pos)
          (LeanXmss.Verification.chainPayload chain d)) := by
  fin_cases pos <;> rfl

theorem trace_recoverChain {source : CheckedProgram} (certificate : CertifiedSubset source)
    (callees : ChainCallees source) (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive = 0) (fits : 52 ≤ source.data.config.bus_words)
    (key : LeanXmss.LeafIndex) (chain : LeanXmss.ChainIndex) (digit : HashSig.WinternitzDigit)
    (m : Message source.data.config.bus_words) (sent : TraceSent trace m) (tag : m ⟨0,by omega⟩ = 0)
    (callee : m ⟨1,by omega⟩ = (4+digit.val).toUInt64)
    (ctx : (m ⟨4,by omega⟩).toBitVec = wireContext key chain digit.val) :
    messageDigestAt m 7 (by omega) = LeanXmss.Verification.recoverChain (m := Id)
      LeanVM.Semantics.keccakF1600 (messageDigestAt m 2 (by omega)) key chain digit (messageDigestAt m 5 (by omega)) := by
  let good := fun (p : Fin 4) ↦ ∀ (msg : Message source.data.config.bus_words), TraceSent trace msg →
    msg ⟨0,by omega⟩=0 → msg ⟨1,by omega⟩=(4+p.val).toUInt64 →
    (msg ⟨4,by omega⟩).toBitVec = wireContext key chain p.val →
    messageDigestAt msg 7 (by omega) = LeanXmss.Verification.recoverChain (m := Id)
      LeanVM.Semantics.keccakF1600 (messageDigestAt msg 2 (by omega)) key chain p (messageDigestAt msg 5 (by omega))
  have terminal : good (Fin.last 3) := by
    intro msg sent tag callee _
    have descriptor (i : Fin source.toConcrete.n_components) (id : i.val=7) :=
      abstract_component_eq source i chainDone (by simpa only [id] using certificate.controls.chain)
    obtain ⟨p,ok,receipt,_⟩ := called_of_send trace valid boundary (by omega) 7 _ (by change 0<1; decide) callees.done descriptor msg sent tag callee
    obtain ⟨lo,hi⟩ := chainDone_returns (by omega) p ok
    rw [← receipt]
    exact congrArg₂ (fun (h l : UInt64) ↦ h.toBitVec ++ l.toBitVec) hi.symm lo.symm
  have advance (pos : Fin 3) (induct : good pos.succ) : good pos.castSucc := by
    intro msg sent tag callee ctx
    have descriptor (i : Fin source.toConcrete.n_components) (id : i.val=4+pos.val) :=
      abstract_component_eq source i (chainStep pos) (by simpa only [id] using certificate.chains.identity pos)
    obtain ⟨p,ok,receipt,psent⟩ := called_of_send trace valid boundary (by omega) (4+pos.val) _
      (by change 0<1; decide) (callees.step pos) descriptor msg sent tag callee
    have spongeMatches (i : Fin source.toConcrete.n_components) (id : i.val=17) :=
      abstract_component_eq source i spongeShort (by simpa only [id] using certificate.sponges.short)
    obtain ⟨s,sponge,shortReceipt,ssent⟩ := called_of_send trace valid boundary (by omega) 17 _ (by change 0<1; decide)
      callees.short spongeMatches (p.send (0 : Fin 2)) (psent (0 : Fin 2))
      (sent_constant (chainStep pos) p ok (0 : Fin 2) ⟨0,by omega⟩ 0 (by simp [chainStep,Array.getD]))
      (sent_constant (chainStep pos) p ok (0 : Fin 2) ⟨1,by omega⟩ 17 (by simp [chainStep,Array.getD]))
    have exceptional := spongeShort_target (by omega) s sponge
    have hash := keccakCall_of_send certificate.sponges callees trace valid boundary fits _ (ssent (0 : Fin 1)) exceptional.1 exceptional.2
    rw [← receipt] at ctx ⊢
    have step := chainStep_transition fits pos key chain p ok ctx s sponge shortReceipt hash
    have nextKey : (p.send (1 : Fin 2)) ⟨1,by omega⟩ = (4+pos.succ.val).toUInt64 := by
      rw [show 4+pos.succ.val=5+pos.val by simp only [Fin.val_succ]; omega]
      exact step.nextId
    have result := induct (p.send (1 : Fin 2)) (psent (1 : Fin 2)) step.nextTag nextKey step.nextContext
    rw [step.endpoint,step.parameter,step.nextDigest] at result
    exact result.trans (recover_step (messageDigestAt (p.receive (0 : Fin 1)) 2 (by omega)) key chain pos
      (messageDigestAt (p.receive (0 : Fin 1)) 5 (by omega))).symm
  have recovered : good digit := Fin.reverseInduction (motive := good) terminal advance digit
  exact recovered m sent tag callee ctx

end RCSModel.XMSS.Production
end
