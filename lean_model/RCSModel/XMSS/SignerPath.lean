module

public import RCSModel.XMSS.SignerDispatch
public import RCSModel.XMSS.PathWalk

/-! The full path for each public signer row, joined to the leaf returned by
its actual WOTS call. The root and public parameter are taken from that row. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

theorem dispatcher_path_bound (fits : 5 ≤ bus) (p : AbstractPermCS.Ports (Message bus) 2 2)
    (valid : (verifyDispatcher.toConcrete bus).toAbstract.relation p) :
    (p.send 1 ⟨4,by omega⟩).toNat < 2^32 := by
  obtain ⟨frame,_,_,sent,_⟩ := valid
  change Frame 768 at frame
  have context := congrFun sent ((1 : Fin 2),⟨4,by omega⟩)
  change evalWord (bitRange 576 32) frame.toField = _ at context
  have decoded := word_to_F128_injective ((bitRange_sliceWord frame 576 32 (by decide) (by decide)).symm.trans context)
  rw [← decoded]
  exact sliceWord_bound frame 576 32 (by decide)

theorem signer_authenticationPath {source : CheckedProgram} (cert : CertifiedSubset source)
    (rom : SignerROM source) (callees : ChainCallees source) (pathCallees : PathCallees source)
    (fits : 52 ≤ source.data.config.bus_words) (claims : List Claim)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract (boundary source claims) trace)
    (m : Message source.data.config.bus_words) (publicRow : m ∈ signerRows source.data.config.bus_words claims) :
    ∃ (wots : Message source.data.config.bus_words) (key : LeanXmss.LeafIndex)
      (path : Fin LeanXmss.logLifetime → HashSig.Digest),
      TraceSent trace wots ∧ wots ⟨0,by omega⟩=0 ∧ wots ⟨1,by omega⟩=8 ∧
      (wots ⟨5,by omega⟩).toNat=key.val ∧
      messageDigestAt wots 3 (by omega) = messageDigestAt m 4 (by omega) ∧
      (∀ i : Fin 4, wots ⟨6+i.val,by omega⟩ = m ⟨6+i.val,by omega⟩) ∧
      messageDigestAt m 2 (by omega) = LeanXmss.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600
        (messageDigestAt m 4 (by omega)) key path 32 (messageDigestAt wots 10 (by omega)) := by
  obtain ⟨p,ok,receipt,sent⟩ := signer_dispatch cert rom (by omega) claims trace valid m publicRow
  have bound := dispatcher_path_bound (by omega) p ok
  let key : LeanXmss.LeafIndex := ⟨(p.send 1 ⟨4,by omega⟩).toNat,bound⟩
  have ctx : PathContext (by omega) key 0 (p.send 1) := by
    constructor
    · exact Nat.div_eq_of_lt (by omega)
    · simpa [key] using Nat.mod_eq_of_lt bound
    · rw [BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow bound
  have callTag (i : Fin 2) : p.send i ⟨0,by omega⟩=0 := by
    apply sent_constant verifyDispatcher p ok i _ 0
    fin_cases i <;> simp [verifyDispatcher,Array.getD]
  have target := verifyDispatcher_targets (by omega) p ok
  obtain ⟨path,proof⟩ := trace_authenticationPath cert callees pathCallees trace valid rfl fits key
    (p.send 1) (sent 1) (callTag 1) target.2.2 ctx
  refine ⟨p.send 0,key,path,sent 0,callTag 0,target.2.1,?_,?_,?_,?_⟩
  · exact congrArg UInt64.toNat (sent_sent_same verifyDispatcher p ok (0 : Fin 2) (1 : Fin 2)
      ⟨5,by omega⟩ ⟨4,by omega⟩ (by simp [verifyDispatcher,Array.getD]))
  · rw [← receipt]
    apply congrArg₂ (fun (hi lo : UInt64) ↦ hi.toBitVec ++ lo.toBitVec)
    · exact sent_received_same verifyDispatcher p ok (0 : Fin 2) (1 : Fin 2)
        ⟨4,by omega⟩ ⟨5,by omega⟩ (by simp [verifyDispatcher,Array.getD])
    · exact sent_received_same verifyDispatcher p ok (0 : Fin 2) (1 : Fin 2)
        ⟨3,by omega⟩ ⟨4,by omega⟩ (by simp [verifyDispatcher,Array.getD])
  · intro i
    rw [← receipt]
    apply sent_received_same verifyDispatcher p ok (0 : Fin 2) (1 : Fin 2)
    fin_cases i <;> simp [verifyDispatcher,Array.getD]
  · have root := verifyDispatcher_root_link (by omega) p ok
    have leaf := verifyDispatcher_leaf_link (by omega) p ok
    have lo := sent_received_same verifyDispatcher p ok (1 : Fin 2) (1 : Fin 2)
      ⟨2,by omega⟩ ⟨4,by omega⟩ (by simp [verifyDispatcher,Array.getD])
    have hi := sent_received_same verifyDispatcher p ok (1 : Fin 2) (1 : Fin 2)
      ⟨3,by omega⟩ ⟨5,by omega⟩ (by simp [verifyDispatcher,Array.getD])
    rw [← receipt]
    simpa only [messageDigestAt,root.1,root.2,hi,lo,← leaf.1,← leaf.2] using proof

end RCSModel.XMSS.Production
end
