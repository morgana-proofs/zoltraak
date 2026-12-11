module

public import RCSModel.XMSS.MerkleSuffix
public import RCSModel.XMSS.PathStepHash

/-! The address words in the Merkle controller resolve to the level and node
index used in a pinned Merkle fold. Bit 32 identifies the single-layer tree. -/

@[expose] public section
namespace RCSModel.XMSS.Production

private theorem level_bits (ctx level : BitVec 64) : advancePathContext ctx level >>> 33 = slice level 0 6 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  interval_cases i <;> simp [advancePathContext,slice]

theorem advanced_level (ctx : BitVec 64) (level : UInt64) (bound : level.toNat ≤ 32) :
    (advancePathContext ctx level.toBitVec).toNat / 2^33 = level.toNat := by
  have eq := congrArg BitVec.toNat (level_bits ctx level.toBitVec)
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,slice_toNat _ _ _ (by decide)] at eq
  simpa [Nat.mod_eq_of_lt (by omega : level.toNat < 64)] using eq

theorem advanced_single_layer (ctx level : BitVec 64) : (advancePathContext ctx level)[32] = ctx[32] := by
  have bit (w : BitVec 64) : (slice w 32 1)[0] = w[32] := by simp [slice]
  exact (bit _).symm.trans ((congrArg (fun w : BitVec 64 ↦ w[0]) (advancePathContext_layer ctx level)).trans (bit _))

theorem pathIndex_right (word : UInt64) (key : LeanXmss.LeafIndex) (level : Nat)
    (index : word.toNat % 2^32 = key.val / 2^level) :
    word.toNat/2 % 2^31 = key.val / 2^(level+1) := by
  calc
    word.toNat/2 % 2^31 = (word.toNat%2^32)/2 := by omega
    _ = (key.val/2^level)/2 := congrArg (·/2) index
    _ = _ := by rw [Nat.div_div_eq_div_mul,Nat.pow_succ 2 level]

theorem pathIndex_side (word : UInt64) (key : LeanXmss.LeafIndex) (level : Nat)
    (index : word.toNat % 2^32 = key.val / 2^level) :
    word.toNat.testBit 0 = key.val.testBit level := by
  calc
    word.toNat.testBit 0 = (word.toNat % 2^32).testBit 0 := by
      rw [Nat.testBit_mod_two_pow]; rfl
    _ = (key.val/2^level).testBit 0 := congrArg (fun n : Nat ↦ n.testBit 0) index
    _ = _ := by rw [Nat.testBit_div_two_pow,Nat.zero_add]

theorem pathIndex_node (word : UInt64) (key : LeanXmss.LeafIndex) (level : Nat)
    (index : word.toNat % 2^32 = key.val / 2^level) :
    (word.toBitVec.extractLsb' 1 31).toNat = key.val / 2^(level+1) := by
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  exact pathIndex_right _ _ _ index

end RCSModel.XMSS.Production
end
