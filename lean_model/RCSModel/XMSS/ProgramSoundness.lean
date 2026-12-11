module

public import RCSModel.XMSS.ProgramCertificate
public import RCSModel.XMSS.PublicSignerRecovery
public import RCSModel.XMSS.LeafHashSound
public import LeanXmss.Codec

/-! Program soundness for the exported single-layer XMSS PermCS and the
production public ROM encoding. Each public row admits a pinned XMSS
signature. No extraction of witness generation is required. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.Extraction.PermCS

/-- Accepting traces produce a valid signature on every public key/message pair.
The bound makes signer ROM addresses distinct as unsigned 64-bit words. -/
theorem trace_sound {source : CheckedProgram} (cert : SoundnessCertificate source) (claims : List Claim)
    (bounded : claims.length ≤ 2^64) (trace : Trace source.toConcrete.toAbstract)
    (valid : Satisfies source.toConcrete.toAbstract (boundary source claims) trace) : BatchAccepts claims := by
  have width := cert.width
  let run : LeafExecution source := ⟨cert.components,cert.rom,cert.origins,width,claims,bounded,trace,valid⟩
  intro claim member
  obtain ⟨i,hi,atRow⟩ := List.mem_iff_getElem.mp member
  have row : (claim,i) ∈ claims.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa [hi] using atRow)
  obtain ⟨entry,first,sig,seq,pp,code,ends,path⟩ := public_signer_recovery cert.components cert.rom cert.chain cert.path
    cert.wots width claims trace valid claim i row
  have leaf := run.recovered_leaf cert.leaf cert.wots cert.chain seq
  rw [pp,ends] at leaf
  refine ⟨sig.toSignature,?_⟩
  unfold Accepts
  rw [LeanXmss.SignatureFields.toSignature_fields]
  refine ⟨code,?_⟩
  unfold recoveredRoot
  rw [leaf] at path
  exact path.symm

theorem program_sound {source : CheckedProgram} (cert : SoundnessCertificate source) (claims : List Claim)
    (bounded : claims.length ≤ 2^64)
    (accepted : AbstractPermCS.Accepts source.toConcrete.toAbstract (boundary source claims)) : BatchAccepts claims := by
  obtain ⟨trace,valid⟩ := accepted
  exact trace_sound cert claims bounded trace valid

/-- The bounded concrete PermCS and the public byte-level reference verifier. -/
theorem concrete_program_sound {source : CheckedProgram} (cert : SoundnessCertificate source)
    (claims : List Claim) (bounded : claims.length ≤ 2^64)
    (accepted : source.toConcrete.Accepts (boundary source claims)) :
    ∀ claim ∈ claims, ∃ signature, LeanXmss.verifyWithKeccak claim.publicKey claim.message signature = true := by
  intro claim present
  obtain ⟨signature,opens⟩ := program_sound cert claims bounded accepted.toAbstract claim present
  exact ⟨signature,(verifyWithKeccak_iff _ _ _).mpr opens⟩

end RCSModel.XMSS.Production
end
