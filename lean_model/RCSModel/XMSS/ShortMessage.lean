module

public import RCSModel.XMSS.ShortChain

/-! The third use of the short sponge in XMSS hashes the 32 public message
bytes and a 16-byte signature randomizer. Its delimiter is in lane ten. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open HashSig LeanVM.Protocol.KeccakHash

def msgHeader (key : BitVec 32) : UInt64 :=
  UInt64.ofBitVec (key.zeroExtend 64 ^^^ (12 <<< 38) ^^^ (1 <<< 51))

def msgShortArgs (p0 p1 hdr m0 m1 m2 m3 r0 r1 : UInt64) (i : Fin 9) : UInt64 :=
  [p0,p1,hdr,m0,m1,m2,m3,r0,r1].getD i.val 0

private theorem msg_address (key : LeanXmss.LeafIndex) :
    shortAddress (msgHeader (BitVec.ofNat 32 key.val)).toBitVec =
      (addressLane (LeanXmss.hashDomainFields (.message key))).toBitVec := by
  simp only [LeanXmss.hashDomainFields,LeanXmss.tweakFields,addressLane,msgHeader,UInt64.toBitVec_ofBitVec]
  generalize BitVec.ofNat 32 key.val = k
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  interval_cases i <;> simp [shortAddress,slice] <;> (repeat' (rw [BitVec.getElem_append]; simp))

private theorem msg_lanes (p0 p1 m0 m1 m2 m3 r0 r1 : UInt64) (key : LeanXmss.LeafIndex) (i : Fin 25) :
    shortInputLane (msgShortArgs p0 p1 (msgHeader (BitVec.ofNat 32 key.val)) m0 m1 m2 m3 r0 r1) i =
      ([p0,p1,addressLane (LeanXmss.hashDomainFields (.message key)),0,m0,m1,m2,m3,r0,r1] ++ shortTrailer 10).getD i.val 0 := by
  have spare (k : BitVec 32) : slice (msgHeader k).toBitVec 45 6 = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j h
    interval_cases j <;> simp [slice,msgHeader]
  have delimiter (k : BitVec 32) : slice (msgHeader k).toBitVec 51 1 = 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j h
    interval_cases j <;> simp [slice,msgHeader]
  fin_cases i <;> simp [shortInputLane,msgShortArgs,shortTrailer,List.replicate_succ,List.getD,
    msg_address,spare,delimiter]

theorem spongeShort_message (fits : 52 ≤ bus)
    (ports : AbstractPermCS.Ports (R1CSKeccakPermCS.Message bus) 1 1)
    (valid : (spongeShort.toConcrete bus).toAbstract.relation ports) (child : KeccakCall fits (ports.send 0))
    (p0 p1 m0 m1 m2 m3 r0 r1 : UInt64) (key : LeanXmss.LeafIndex) (message : HashSig.Message)
    (encoded : message.bytes.toList = [m0,m1,m2,m3].flatMap wordBytes)
    (args : (fun j : Fin 9 ↦ ports.receive 0 ⟨2+j.val,by omega⟩) =
      msgShortArgs p0 p1 (msgHeader (BitVec.ofNat 32 key.val)) m0 m1 m2 m3 r0 r1) :
    (ports.receive 0 ⟨12,by omega⟩).toBitVec ++ (ports.receive 0 ⟨11,by omega⟩).toBitVec =
      LeanXmss.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600 (p1.toBitVec ++ p0.toBitVec)
        key message (r1.toBitVec ++ r0.toBitVec) := by
  let address := LeanXmss.hashDomainFields (.message key)
  let payload := message.bytes.toList ++ littleEndianBytes 16 (r1.toBitVec ++ r0.toBitVec)
  apply spongeShort_th fits ports valid child (p1.toBitVec ++ p0.toBitVec) address payload
  · simp [LeanXmss.thInput,hasherInput,LeanXmss.addressBytes,payload,littleEndianBytes,rate]
  · intro i
    rw [spongeShort_inputs (by omega) ports valid i,args]
    have bytes : LeanXmss.thInput (p1.toBitVec ++ p0.toBitVec) address payload =
        [p0,p1,addressLane address,0,m0,m1,m2,m3,r0,r1].flatMap wordBytes := by
      simp only [LeanXmss.thInput,hasherInput,payload,encoded,address_bytes,split128_bytes,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [bytes,shortHashState_words _ (Or.inr rfl)]
    exact msg_lanes _ _ _ _ _ _ _ _ _ _

end RCSModel.XMSS.Production
end
