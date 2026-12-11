module

public import RCSModel.XMSS.ShortBlockWords
public import RCSModel.XMSS.ShortLanes

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-! Byte layout of a pinned Winternitz chain step. The chain number is the low
word of the second payload field, outside the address word. -/
@[expose] public section
namespace RCSModel.XMSS.Production

open HashSig LeanVM.Protocol.KeccakHash

theorem split128_bytes (lo hi : UInt64) :
    littleEndianBytes 16 (hi.toBitVec ++ lo.toBitVec) = wordBytes lo ++ wordBytes hi := by
  apply List.ext_getElem (by simp [littleEndianBytes,wordBytes])
  intro i h _
  have bound : i < 16 := by simpa [littleEndianBytes] using h
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j inside
  interval_cases i <;> interval_cases j <;> simp [littleEndianBytes,wordBytes] <;>
    (repeat' (rw [BitVec.getElem_append] <;> simp))

def addressLane (fields : LeanXmss.TweakFields) : UInt64 :=
  UInt64.ofBitVec ((fields.step ++ fields.tag) ++ (fields.hi ++ fields.lo))

theorem address_bytes (fields : LeanXmss.TweakFields) :
    LeanXmss.addressBytes fields = wordBytes (addressLane fields) ++ wordBytes 0 := by
  apply List.ext_getElem (by simp [LeanXmss.addressBytes,littleEndianBytes,wordBytes])
  intro i h _
  have bound : i < 16 := by simpa [LeanXmss.addressBytes,littleEndianBytes] using h
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j inside
  interval_cases i <;> interval_cases j <;>
    simp [LeanXmss.addressBytes,littleEndianBytes,wordBytes,addressLane] <;>
    (repeat' (rw [BitVec.getElem_append] <;> simp))

theorem chainInput_bytes (pp0 pp1 v0 v1 : UInt64) (key : LeanXmss.LeafIndex)
    (chain : LeanXmss.ChainIndex) (step : ChainStep) :
    LeanXmss.thInput (pp1.toBitVec ++ pp0.toBitVec) (LeanXmss.hashDomainFields (.chain key step))
        (LeanXmss.Verification.chainPayload chain (v1.toBitVec ++ v0.toBitVec)) =
      [pp0,pp1,addressLane (LeanXmss.hashDomainFields (.chain key step)),0,v0,v1,chain.val.toUInt64,0].flatMap wordBytes := by
  have ix : BitVec.ofNat 128 chain.val = (0 : UInt64).toBitVec ++ chain.val.toUInt64.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have small : chain.val < 64 := chain.isLt
    show chain.val % 2^128 = (0 <<< 64) ||| (chain.val % 2^64)
    simp only [Nat.zero_shiftLeft,Nat.zero_or]
    omega
  simp only [LeanXmss.thInput,hasherInput,LeanXmss.Verification.chainPayload,ix,
    split128_bytes,address_bytes,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

/-- Call arguments supplied by a chain step, in the order read by component 17. -/
def chainShortArgs (pp0 pp1 header v0 v1 : UInt64) (i : Fin 9) : UInt64 :=
  [pp0,pp1,header,v0,v1,0,0,1,0].getD i.val 0

private theorem chain_lanes (pp0 pp1 header v0 v1 addr ordinal : UInt64)
    (a : shortAddress header.toBitVec = addr.toBitVec)
    (o : slice header.toBitVec 45 6 = ordinal.toBitVec)
    (d : slice header.toBitVec 51 1 = 0) (i : Fin 25) :
    shortInputLane (chainShortArgs pp0 pp1 header v0 v1) i =
      ([pp0,pp1,addr,0,v0,v1,ordinal,0] ++ shortTrailer 8).getD i.val 0 := by
  fin_cases i <;> simp [shortInputLane,chainShortArgs,shortTrailer,List.replicate_succ,a,o,d,List.getD]

def chainWireHeader (key : LeanXmss.LeafIndex) (chain : LeanXmss.ChainIndex) (step : ChainStep) : UInt64 :=
  UInt64.ofBitVec (chainHeader (chainContext (BitVec.ofNat 32 key.val)
      (BitVec.ofNat 6 chain.val) (BitVec.ofNat 2 step.val)))

private theorem packAddress (key : BitVec 32) (step : BitVec 2) :
    key.zeroExtend 64 ^^^ ((1 : BitVec 64) <<< 56) ^^^ (step.zeroExtend 64 <<< 61) =
      ((step.zeroExtend 3 ++ (1 : BitVec 5)) ++ ((0 : BitVec 24) ++ key)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  interval_cases i <;> simp <;> (repeat' (rw [BitVec.getElem_append] <;> simp))

private theorem header_address (key : LeanXmss.LeafIndex) (chain : LeanXmss.ChainIndex) (step : ChainStep) :
    shortAddress (chainWireHeader key chain step).toBitVec =
      (addressLane (LeanXmss.hashDomainFields (.chain key step))).toBitVec := by
  rw [chainWireHeader, UInt64.toBitVec_ofBitVec,chain_address]
  have stepBound : step.val < 3 := step.isLt
  have stepFit : BitVec.ofNat 3 step.val = (BitVec.ofNat 2 step.val).zeroExtend 3 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : step.val < 4),Nat.mod_eq_of_lt (by omega : step.val < 8)]
  simp only [addressLane, LeanXmss.hashDomainFields, LeanXmss.tweakFields, UInt64.toBitVec_ofBitVec,stepFit]
  exact packAddress _ _

/-- The chain step's receipt returns the scheme hash of the actual two-word input.
The only port premise describes the nine words supplied by the parent chain step. -/
theorem spongeShort_chain (fits : 52 ≤ bus)
    (ports : AbstractPermCS.Ports (R1CSKeccakPermCS.Message bus) 1 1)
    (valid : (spongeShort.toConcrete bus).toAbstract.relation ports)
    (child : KeccakCall fits (ports.send 0)) (pp0 pp1 v0 v1 : UInt64)
    (key : LeanXmss.LeafIndex) (chain : LeanXmss.ChainIndex) (step : ChainStep)
    (args : (fun j : Fin 9 ↦ ports.receive 0 ⟨2+j.val,by omega⟩) =
      chainShortArgs pp0 pp1 (chainWireHeader key chain step) v0 v1) :
    (ports.receive 0 ⟨12,by omega⟩).toBitVec ++ (ports.receive 0 ⟨11,by omega⟩).toBitVec =
      LeanXmss.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600
        (pp1.toBitVec ++ pp0.toBitVec) (.chain key step)
        (LeanXmss.Verification.chainPayload chain (v1.toBitVec ++ v0.toBitVec)) := by
  let address := LeanXmss.hashDomainFields (.chain key step)
  let payload := LeanXmss.Verification.chainPayload chain (v1.toBitVec ++ v0.toBitVec)
  apply spongeShort_th fits ports valid child (pp1.toBitVec ++ pp0.toBitVec) address payload
  · simp [LeanXmss.thInput,hasherInput,address,payload,LeanXmss.Verification.chainPayload,
      LeanXmss.addressBytes,littleEndianBytes,rate]
  · intro i
    rw [spongeShort_inputs (by omega) ports valid i,args]
    dsimp only [address,payload]
    rw [chainInput_bytes,shortHashState_words _ (Or.inl rfl)]
    apply chain_lanes _ _ _ _ _ _ _ (header_address key chain step)
    · rw [chainWireHeader, UInt64.toBitVec_ofBitVec,chain_payload_ordinal]
      apply BitVec.eq_of_toNat_eq
      have bound : chain.val < 64 := chain.isLt
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : chain.val<2^64)]
    · simp only [chainWireHeader,UInt64.toBitVec_ofBitVec,chainHeader,chainContext,slice]
      apply BitVec.eq_of_getLsbD_eq
      intro j inside
      interval_cases j <;> simp

end RCSModel.XMSS.Production
end
