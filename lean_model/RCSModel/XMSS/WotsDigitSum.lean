module

public import RCSModel.XMSS.WotsDigits
public import Mathlib.Algebra.BigOperators.Intervals

/-! Each WOTS block contributes exactly the sum of its active message digits.
The inactive calls do not contribute to the eight-bit checksum. -/

@[expose] public section
namespace RCSModel.XMSS.Production

def digestDigit (d : HashSig.Digest) (i : Nat) : Nat := (d.extractLsb' (2*i) 2).toNat
def checksumPrefix (d : HashSig.Digest) (n : Nat) : Nat := ∑ i ∈ Finset.range n, digestDigit d i

private theorem inactiveMask : ∀ (a : Fin 8) (i : Fin 9), blockCount a ≤ i.val →
    (digitMaskTable a).toBitVec.extractLsb' (2*i.val) 2 = 0 := by decide

private theorem inactiveDigit (lo : UInt64) (a : Fin 8) (i : Fin 9) (dead : blockCount a ≤ i.val) :
    (blockDigit (lo &&& digitMaskTable a) i).val=0 := by
  have bits : (lo &&& digitMaskTable a).toBitVec.extractLsb' (2*i.val) 2 = 0 := by
    rw [UInt64.toBitVec_and,BitVec.extractLsb'_and,inactiveMask a i dead]
    simp
  have nat := congrArg BitVec.toNat bits
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at nat
  exact nat

theorem checksum_block (a : Fin 8) (hi lo : UInt64) (digest : HashSig.Digest)
    (shift : hi.toBitVec ++ lo.toBitVec = digest >>> (2*blockStart a)) :
    checksumPrefix digest (blockStart a) +
      (∑ i ∈ Finset.range 9, (lo &&& digitMaskTable a).toNat / 2^(2*i)%4) =
      checksumPrefix digest (blockStart a+blockCount a) := by
  have count : blockCount a ≤ 9 := by fin_cases a <;> decide
  unfold checksumPrefix
  rw [Finset.sum_range_add]
  apply congrArg (_+·)
  rw [← Finset.sum_range_add_sum_Ico _ count]
  have zero : (∑ i ∈ Finset.Ico (blockCount a) 9, (lo &&& digitMaskTable a).toNat / 2^(2*i)%4)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨dead,bound⟩ := Finset.mem_Ico.mp hi
    exact inactiveDigit lo a ⟨i,bound⟩ dead
  rw [zero,Nat.add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have live := Finset.mem_range.mp hi
  let lane : Fin 9 := ⟨i,by omega⟩
  have equal := congrArg Fin.val (blockDigit_of_digest a lane live _ _ digest shift)
  change (lo &&& digitMaskTable a).toNat/2^(2*i)%4 = digestDigit digest (blockChainIndex a lane).val at equal
  rw [index_at_lane a lane live] at equal
  exact equal

theorem full_checksum (digest : HashSig.Digest) (sum : checksumPrefix digest 64=133) :
    LeanXmss.Codeword.Valid digest := by
  unfold LeanXmss.Codeword.Valid HashSig.digitSum
  change (∑ i : Fin 64, digestDigit digest i.val)=133
  rw [Fin.sum_univ_eq_sum_range (digestDigit digest)]
  exact sum

end RCSModel.XMSS.Production
end
