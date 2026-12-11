module

public import RCSModel.XMSS.SignerBytes
public import RCSModel.XMSS.SignerPath

/-! The public-key form of the Merkle opening theorem. The WOTS call gets the
four words of this exact occurrence's message and uses the same public
parameter, leaf index and recovered leaf as the Merkle opening. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

theorem public_signer_path {source : CheckedProgram} (cert : CertifiedSubset source)
    (rom : SignerROM source) (callees : ChainCallees source) (pathCallees : PathCallees source)
    (fits : 52 ≤ source.data.config.bus_words) (claims : List Claim)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract (boundary source claims) trace)
    (claim : Claim) (address : Nat) (member : (claim,address) ∈ claims.zipIdx) :
    ∃ (wots : Message source.data.config.bus_words) (key : LeanXmss.LeafIndex)
      (path : Fin LeanXmss.logLifetime → HashSig.Digest),
      TraceSent trace wots ∧ wots ⟨0,by omega⟩=0 ∧ wots ⟨1,by omega⟩=8 ∧
      (wots ⟨5,by omega⟩).toNat=key.val ∧ messageDigestAt wots 3 (by omega)=claim.publicKey.fields.parameter ∧
      (∀ i : Fin 4, wots ⟨6+i.val,by omega⟩ = claim.words[4+i.val]) ∧
      claim.publicKey.fields.root = LeanXmss.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600
        claim.publicKey.fields.parameter key path 32 (messageDigestAt wots 10 (by omega)) := by
  let m := busMessage source.data.config.bus_words 2 address.toUInt64 claim.words.toList
  have present : m ∈ signerRows source.data.config.bus_words claims := List.mem_map.mpr ⟨(claim,address),member,rfl⟩
  obtain ⟨wots,key,path,sent,tag,target,index,pp,msg,root⟩ :=
    signer_authenticationPath cert rom callees pathCallees fits claims trace valid m present
  have rootWords : messageDigestAt m 2 (by omega) = claim.publicKey.fields.root := by
    simpa [messageDigestAt,m,busMessage,List.getD,HashSig.Digest,HashSig.digestBits] using claim.words_root
  have parameter : messageDigestAt m 4 (by omega) = claim.publicKey.fields.parameter := by
    simpa [messageDigestAt,m,busMessage,List.getD,HashSig.Digest,HashSig.digestBits] using claim.words_parameter
  rw [rootWords,parameter] at root
  refine ⟨wots,key,path,sent,tag,target,index,pp.trans parameter,?_,root⟩
  intro i
  exact (msg i).trans (by fin_cases i <;> simp [m,busMessage,List.getD])

end RCSModel.XMSS.Production
end
