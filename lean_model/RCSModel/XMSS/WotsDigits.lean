module

public import RCSModel.XMSS.WotsRouting
public import RCSModel.XMSS.Specification

/-! Identification of each active formatter lane with its pinned scheme digit.
Masking unused lanes and shifting the digest preserve all live digits. -/

@[expose] public section
namespace RCSModel.XMSS.Production

def blockChainIndex (active : Fin 8) (lane : Fin 9) : LeanXmss.ChainIndex :=
  ⟨(blockStart active+lane.val)%64,Nat.mod_lt _ (by decide)⟩

def blockDigit (digits : UInt64) (lane : Fin 9) : HashSig.WinternitzDigit :=
  ⟨digits.toNat / 2^(2*lane.val)%4,Nat.mod_lt _ (by decide)⟩

private theorem mask_at_lane : ∀ (active : Fin 8) (lane : Fin 9), lane.val < blockCount active →
    (digitMaskTable active).toBitVec.extractLsb' (2*lane.val) 2 = BitVec.allOnes 2 := by decide

theorem index_at_lane : ∀ (active : Fin 8) (lane : Fin 9), lane.val < blockCount active →
    (blockChainIndex active lane).val = blockStart active + lane.val := by decide

theorem blockDigit_of_digest (active : Fin 8) (lane : Fin 9) (live : lane.val < blockCount active)
    (hi lo : UInt64) (digest : HashSig.Digest)
    (shift : hi.toBitVec ++ lo.toBitVec = digest >>> (2*blockStart active)) :
    blockDigit (lo &&& digitMaskTable active) lane = HashSig.digestDigits digest (blockChainIndex active lane) := by
  have width : 2*lane.val+2 ≤ 64 := by omega
  have low := congrArg (fun d : HashSig.Digest ↦ d.extractLsb' (2*lane.val) 2) shift
  change (hi.toBitVec ++ lo.toBitVec).extractLsb' (2*lane.val) 2 =
    (digest >>> (2*blockStart active)).extractLsb' (2*lane.val) 2 at low
  rw [BitVec.extractLsb'_append_eq_of_add_le width] at low
  have bits : (lo &&& digitMaskTable active).toBitVec.extractLsb' (2*lane.val) 2 =
      digest.extractLsb' (2*(blockChainIndex active lane).val) 2 := by
    rw [UInt64.toBitVec_and,BitVec.extractLsb'_and,mask_at_lane active lane live,BitVec.and_allOnes,low,
      index_at_lane active lane live]
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_ushiftRight]
    rw [show 2*blockStart active+(2*lane.val+i)=2*(blockStart active+lane.val)+i by omega]
  apply Fin.ext
  change (lo &&& digitMaskTable active).toNat/2^(2*lane.val)%4 =
    (digest.extractLsb' (2*(blockChainIndex active lane).val) 2).toNat
  rw [← bits,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  rfl

end RCSModel.XMSS.Production
end
