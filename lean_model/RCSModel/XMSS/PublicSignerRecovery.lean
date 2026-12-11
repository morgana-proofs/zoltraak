module

public import RCSModel.XMSS.PublicSignerPath
public import RCSModel.XMSS.WotsAllEndpoints

/-! Per-signer recovery from an accepting production PermCS trace up to the
multi-block leaf sponge. The randomizer, chain values, leaf index and path
are all recovered from that same execution. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

theorem public_signer_recovery {source : CheckedProgram} (cert : CertifiedSubset source)
    (rom : SignerROM source) (callees : ChainCallees source) (pathCallees : PathCallees source)
    (wotsCallees : WotsCallees source) (fits : 52 ≤ source.data.config.bus_words) (claims : List Claim)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract (boundary source claims) trace)
    (claim : Claim) (address : Nat) (member : (claim,address) ∈ claims.zipIdx) :
    ∃ (wots first : Message source.data.config.bus_words) (signature : LeanXmss.SignatureFields),
      let digest := XMSS.messageDigest claim.publicKey.fields claim.message signature
      ∃ sequence : WotsSequence cert trace fits wots first signature.leafIndex digest,
        messageDigestAt wots 3 (by omega) = claim.publicKey.fields.parameter ∧
        LeanXmss.Codeword.Valid digest ∧
        sequence.formatterEndpoints = XMSS.endpoints claim.publicKey.fields signature digest ∧
        claim.publicKey.fields.root = LeanXmss.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600
          claim.publicKey.fields.parameter signature.leafIndex signature.authenticationPath 32 (messageDigestAt wots 10 (by omega)) := by
  obtain ⟨wots,key,path,sent,tag,target,keyIn,pp,words,root⟩ :=
    public_signer_path cert rom callees pathCallees fits claims trace valid claim address member
  have encoded : claim.message.bytes.toList =
      [wots ⟨6,by omega⟩,wots ⟨7,by omega⟩,wots ⟨8,by omega⟩,wots ⟨9,by omega⟩].flatMap LeanVM.Protocol.KeccakHash.wordBytes := by
    rw [← claim.words_message]
    apply congrArg (List.flatMap LeanVM.Protocol.KeccakHash.wordBytes)
    exact congrArg₂ List.cons (words 0).symm (congrArg₂ List.cons (words 1).symm
      (congrArg₂ List.cons (words 2).symm (congrArg (fun x => [x]) (words 3).symm)))
  obtain ⟨first,blockSent,start⟩ :=
    trace_wotsStart cert callees wotsCallees trace valid rfl fits wots sent tag target key keyIn claim.message encoded
  obtain ⟨randomizer,⟨seq⟩⟩ := trace_wotsSequence cert wotsCallees trace valid rfl fits blockSent key keyIn claim.message start
  rw [pp] at seq
  let signature : LeanXmss.SignatureFields := ⟨key,randomizer,seq.signatureValues,path⟩
  refine ⟨wots,first,signature,seq,pp,seq.validDigest,?_,root⟩
  funext i
  have same := seq.allEndpoints callees valid rfl i
  rw [pp] at same
  exact same

end RCSModel.XMSS.Production
end
