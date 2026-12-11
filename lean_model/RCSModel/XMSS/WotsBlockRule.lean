module

public import RCSModel.XMSS.WotsChecksumMessages
public import RCSModel.XMSS.WotsChainMessages
public import RCSModel.XMSS.WotsPending
public import RCSModel.XMSS.WotsCopies
public import RCSModel.XMSS.WotsTokenProgress

/-! The actual WOTS block's local machine-word rule. This is a consequence of
its extracted source relation, not a description of the witness generator. -/

set_option maxHeartbeats 400000
set_option pp.maxSteps 200
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

abbrev WotsPorts (lookups : CertifiedWotsLookups program) (bus : Nat) :=
  AbstractPermCS.Ports (Message bus) lookups.decoder.source.component.sends.size
    lookups.decoder.source.component.receives.size

def wotsInput (lookups : CertifiedWotsLookups program) (ports : WotsPorts lookups bus) : Message bus :=
  ports.receive ⟨0,by rw [lookups.receipt]; decide⟩
def wotsNext (lookups : CertifiedWotsLookups program) (ports : WotsPorts lookups bus) : Message bus :=
  ports.send ⟨10,by rw [lookups.sends]; decide⟩
def wotsFormatter (lookups : CertifiedWotsLookups program) (ports : WotsPorts lookups bus) : Message bus :=
  ports.send ⟨9,by rw [lookups.sends]; decide⟩
def wotsChain (lookups : CertifiedWotsLookups program) (ports : WotsPorts lookups bus)
    (ordinal : Fin 9) : Message bus := ports.send ⟨ordinal.val,by rw [lookups.sends]; omega⟩

structure WotsBlockRule (lookups : CertifiedWotsLookups program) (width : 27 ≤ bus)
    (ports : WotsPorts lookups bus) (active : Fin 8) (digits : UInt64) : Prop where
  tokenIndex : (wotsInput lookups ports ⟨2,by omega⟩).toNat % 8 = active.val
  nextToken : (wotsNext lookups ports ⟨2,by omega⟩).toNat = (wotsInput lookups ports ⟨2,by omega⟩).toNat+1
  sharedNextToken : wotsFormatter lookups ports ⟨3,by omega⟩ = wotsNext lookups ports ⟨2,by omega⟩
  targets : wotsFormatter lookups ports ⟨1,by omega⟩ = formatterTable active ∧
    wotsNext lookups ports ⟨1,by omega⟩ = successorTable active ∧
    wotsFormatter lookups ports ⟨4,by omega⟩ = returnTable active
  maskedDigits : digits = wotsInput lookups ports ⟨6,by omega⟩ &&& digitMaskTable active
  digestShift : ((wotsNext lookups ports ⟨7,by omega⟩).toBitVec ++ (wotsNext lookups ports ⟨6,by omega⟩).toBitVec) =
    ((wotsInput lookups ports ⟨7,by omega⟩).toBitVec ++ (wotsInput lookups ports ⟨6,by omega⟩).toBitVec) >>> (2*blockCount active)
  checksum : (wotsInput lookups ports ⟨8,by omega⟩).toNat +
    (∑ i ∈ Finset.range 9,digits.toNat/2^(2*i)%4) = (wotsNext lookups ports ⟨8,by omega⟩).toNat
  context : wotsNext lookups ports ⟨5,by omega⟩ = wotsInput lookups ports ⟨5,by omega⟩
  chainInputs : ∀ ordinal : Fin 9,
    (wotsChain lookups ports ordinal ⟨1,by omega⟩).toBitVec = 4 ^^^ digitPosition digits active ordinal ∧
    (wotsChain lookups ports ordinal ⟨4,by omega⟩).toBitVec =
      (wotsInput lookups ports ⟨5,by omega⟩).toBitVec ^^^ (ordinalTable ordinal active).toBitVec ^^^
        (digitPosition digits active ordinal <<< 39)
  endpoints : ∀ ordinal : Fin 9, ∀ bit : Fin 2,
    wotsFormatter lookups ports ⟨9+2*ordinal.val+bit.val,by omega⟩ = wotsChain lookups ports ordinal ⟨7+bit.val,by omega⟩
  parameters : ∀ bit : Fin 2,
    (∀ ordinal : Fin 9, wotsChain lookups ports ordinal ⟨2+bit.val,by omega⟩ = wotsInput lookups ports ⟨3+bit.val,by omega⟩) ∧
    wotsFormatter lookups ports ⟨5+bit.val,by omega⟩ = wotsInput lookups ports ⟨3+bit.val,by omega⟩ ∧
    wotsNext lookups ports ⟨3+bit.val,by omega⟩ = wotsInput lookups ports ⟨3+bit.val,by omega⟩
  formatterState : wotsFormatter lookups ports ⟨2,by omega⟩ = wotsInput lookups ports ⟨2,by omega⟩ ∧
    wotsFormatter lookups ports ⟨7,by omega⟩ = wotsInput lookups ports ⟨5,by omega⟩ ∧
    wotsFormatter lookups ports ⟨8,by omega⟩ = wotsInput lookups ports ⟨9,by omega⟩
  pending : wotsNext lookups ports ⟨9,by omega⟩ =
    if active.val=0 then wotsChain lookups ports 6 ⟨8,by omega⟩
    else if active.val=2 ∨ active.val=4 ∨ active.val=6 then wotsChain lookups ports 8 ⟨8,by omega⟩ else 0
  returnedLeaf : wotsNext lookups ports ⟨10,by omega⟩ = wotsInput lookups ports ⟨10,by omega⟩ ∧
    wotsNext lookups ports ⟨11,by omega⟩ = wotsInput lookups ports ⟨11,by omega⟩
  callTags : ∀ slot, ports.send slot ⟨0,by omega⟩ = 0

/-- One common token index and one common masked digit word govern every operation. -/
theorem wotsBlock_sound {program : CheckedProgram} (lookups : CertifiedWotsLookups program)
    (routing : WotsRouting lookups) (direct : WotsDirectPorts lookups) (width : 27 ≤ bus)
    (ports : WotsPorts lookups bus)
    (valid : (lookups.decoder.source.component.toConcrete bus).toAbstract.relation ports) :
    ∃ active : Fin 8, ∃ digits : UInt64, WotsBlockRule lookups width ports active digits := by
  obtain ⟨active,token,formatter,successor,returnTo⟩ := lookups.targets (by omega) ports valid
  obtain ⟨sumIndex,digits,sumToken,masked,checksum⟩ := direct.checksum (by omega) ports valid
  have sumSame : sumIndex=active := Fin.ext (by omega)
  subst sumIndex
  obtain ⟨shiftIndex,shiftToken,shift⟩ := direct.digest_shift (by omega) ports valid
  have shiftSame : shiftIndex=active := Fin.ext (by omega)
  subst shiftIndex
  obtain ⟨chainIndex,chainDigits,chainToken,chainMask,chains⟩ := routing.chain_calls (by omega) ports valid
  have chainSame : chainIndex=active := Fin.ext (by omega)
  subst chainIndex
  have digitsSame : chainDigits=digits := chainMask.trans masked.symm
  rw [digitsSame] at chains
  obtain ⟨pendingIndex,pendingToken,pending⟩ := routing.pending_word direct (by omega) ports valid
  have pendingSame : pendingIndex=active := Fin.ext (by omega)
  subst pendingIndex
  refine ⟨active,digits,{
    tokenIndex := token
    nextToken := (routing.token_progress (by omega) ports valid).1
    sharedNextToken := (routing.token_progress (by omega) ports valid).2
    targets := ⟨formatter,successor,returnTo⟩
    maskedDigits := masked
    digestShift := shift
    checksum := checksum
    context := direct.successor_context (by omega) ports valid
    chainInputs := by
      intro ordinal
      constructor
      · exact (chains ordinal).1
      · exact (chains ordinal).2
    endpoints := by
      intro ordinal bit
      simpa only [wotsFormatter,wotsChain] using direct.endpoints width ports valid ordinal bit
    parameters := direct.parameter_links (by omega) ports valid
    formatterState := direct.formatter_state_args (by omega) ports valid
    pending := pending
    returnedLeaf := direct.return_link (by omega) ports valid
    callTags := direct.call_tags (by omega) ports valid }⟩

end RCSModel.XMSS.Production
