module

public import RCSModel.XMSS.ShortChain
public import RCSModel.XMSS.PathViews

/-! The short-sponge call made by a single-layer Merkle path step. The level
and the parent node index are the two address fields read by the pinned XMSS
node hash. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open HashSig LeanVM.Protocol.KeccakHash

def nodeShortArgs (p0 p1 header l0 l1 r0 r1 : UInt64) (i : Fin 9) : UInt64 :=
  [p0,p1,header,l0,l1,r0,r1,1,0].getD i.val 0

/-- The index has shifted right once, leaving at most 31 bits. -/
def nodeHeader (index : BitVec 31) (level : BitVec 6) : UInt64 :=
  UInt64.ofBitVec (index.zeroExtend 64 ^^^ (level.zeroExtend 64 <<< 32) ^^^ (3 <<< 38))

theorem pathHeader_as_node (context level : BitVec 64) (singleLayer : context[32] = false) :
    pathHashHeader context level =
      (nodeHeader (context.extractLsb' 1 31) (level.extractLsb' 0 6)).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  interval_cases i <;> simp [pathHashHeader,nodeHeader,slice,singleLayer]

private theorem node_fields (index : BitVec 31) (level : BitVec 6) :
    shortAddress (nodeHeader index level).toBitVec =
      (addressLane (LeanXmss.hashDomainFields (.node level.toNat index.toNat))).toBitVec := by
  have hi : BitVec.ofNat 24 level.toNat = level.zeroExtend 24 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  have lo : BitVec.ofNat 32 index.toNat = index.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  simp only [addressLane,LeanXmss.hashDomainFields,LeanXmss.tweakFields,
    UInt64.toBitVec_ofBitVec,hi,lo,nodeHeader]
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  interval_cases i <;> simp [shortAddress,slice] <;>
    (repeat' (rw [BitVec.getElem_append]; simp))

private theorem node_lanes (p0 p1 l0 l1 r0 r1 : UInt64) (index : BitVec 31) (level : BitVec 6)
    (i : Fin 25) :
    shortInputLane (nodeShortArgs p0 p1 (nodeHeader index level) l0 l1 r0 r1) i =
      ([p0,p1,addressLane (LeanXmss.hashDomainFields (.node level.toNat index.toNat)),0,l0,l1,r0,r1] ++
        shortTrailer 8).getD i.val 0 := by
  have high (k : Nat) (hk : k=45 ∨ k=51) (w : Nat) : slice (nodeHeader index level).toBitVec k w = 0 := by
    rcases hk with rfl | rfl <;> apply BitVec.eq_of_getLsbD_eq <;> intro j inside <;>
      interval_cases j <;> simp [slice,nodeHeader]
  fin_cases i <;> simp [shortInputLane,nodeShortArgs,shortTrailer,List.replicate_succ,List.getD,
    node_fields,high 45 (Or.inl rfl) 6,high 51 (Or.inr rfl) 1]

theorem spongeShort_node (fits : 52 ≤ bus)
    (ports : AbstractPermCS.Ports (R1CSKeccakPermCS.Message bus) 1 1)
    (valid : (spongeShort.toConcrete bus).toAbstract.relation ports)
    (child : KeccakCall fits (ports.send 0)) (p0 p1 l0 l1 r0 r1 : UInt64)
    (index : BitVec 31) (level : BitVec 6)
    (args : (fun j : Fin 9 ↦ ports.receive 0 ⟨2+j.val,by omega⟩) =
      nodeShortArgs p0 p1 (nodeHeader index level) l0 l1 r0 r1) :
    (ports.receive 0 ⟨12,by omega⟩).toBitVec ++ (ports.receive 0 ⟨11,by omega⟩).toBitVec =
      LeanXmss.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600
        (p1.toBitVec ++ p0.toBitVec) (.node level.toNat index.toNat)
        (OverPermutation.nodePayload (l1.toBitVec ++ l0.toBitVec) (r1.toBitVec ++ r0.toBitVec)) := by
  let address := LeanXmss.hashDomainFields (.node level.toNat index.toNat)
  let payload := OverPermutation.nodePayload (l1.toBitVec ++ l0.toBitVec) (r1.toBitVec ++ r0.toBitVec)
  apply spongeShort_th fits ports valid child (p1.toBitVec ++ p0.toBitVec) address payload
  · simp [LeanXmss.thInput,hasherInput,payload,OverPermutation.nodePayload,LeanXmss.addressBytes,
      littleEndianBytes,rate]
  · intro i
    rw [spongeShort_inputs (by omega) ports valid i,args]
    have bytes : LeanXmss.thInput (p1.toBitVec ++ p0.toBitVec) address payload =
        [p0,p1,addressLane address,0,l0,l1,r0,r1].flatMap wordBytes := by
      simp only [LeanXmss.thInput,hasherInput,payload,OverPermutation.nodePayload,split128_bytes,
        address_bytes,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [bytes,shortHashState_words _ (Or.inl rfl)]
    exact node_lanes _ _ _ _ _ _ _ _ _

end RCSModel.XMSS.Production
end
