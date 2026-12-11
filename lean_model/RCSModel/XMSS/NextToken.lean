module

public import RCSModel.XMSS.WotsRouting

/-! Word-level view of the actual WOTS token update. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def advanceBlockToken (token : BitVec 64) (active : Fin 8) : BitVec 64 :=
  (token &&& BitVec.ofNat 64 (2^64-16)) ^^^ BitVec.ofNat 64 (active.val+1)

private theorem nextBlock_high (active : Fin 8) (bit : Nat) (high : 4 ≤ bit) :
    (nextBlockTable active).toBitVec.getLsbD bit = false := by
  have bound : (nextBlockTable active).toNat < 2^4 := by
    change (active.val+1)%2^64 < 2^4
    have range := active.isLt
    omega
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le bound
    (Nat.pow_le_pow_right (by decide : 0 < 2) high))

/-- The high token bits are preserved and the low nibble is replaced by block+1. -/
theorem nextToken_view {words} (frame : Frame (64*words)) (enough : 9 ≤ words)
    (active : Fin 8)
    (selectors : ∀ index : Fin 8, frame ⟨512+index.val,by omega⟩ = if index=active then 1 else 0) :
    (affineWord nextTokenForms frame).toBitVec =
      advanceBlockToken (packedFrame (frameWord frame ⟨0,by omega⟩)).toBitVec active := by
  have encoding : (nextBlockTable active).toBitVec = BitVec.ofNat 64 (active.val+1) :=
    UInt64.toBitVec_ofNat' _
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  rw [affineWord_getLsbD nextTokenForms frame (by simp [nextTokenForms]) ⟨bit,bound⟩]
  simp only [nextTokenForms,Array.size_ofFn,Array.getElem_ofFn,bound,↓reduceDIte]
  by_cases low : bit < 4
  · simp only [low,↓reduceIte]
    rw [lookupForm_evaluation frame (by omega) active selectors]
    have binary (value : Bool) : decide (bitField value ≠ 0)=value := by cases value <;> decide
    rw [binary,encoding]
    interval_cases bit <;> simp [advanceBlockToken]
  · simp only [low,↓reduceIte]
    rw [evalBitForm_single frame bit (by omega) false]
    simp only [Bool.false_eq_true,↓reduceIte,add_zero]
    have high := nextBlock_high active bit (by omega)
    rw [encoding] at high
    interval_cases bit <;>
      simp_all [advanceBlockToken,frameWord_getElem]

private theorem nextBlock_small (active : Fin 8) :
    BitVec.ofNat 64 (active.val+1) = (BitVec.ofNat 4 (active.val+1)).zeroExtend 64 := by
  revert active
  decide

theorem advanceBlockToken_low (token : BitVec 64) (active : Fin 8) :
    slice (advanceBlockToken token active) 0 4 = BitVec.ofNat 64 (active.val+1) := by
  rw [advanceBlockToken,nextBlock_small]
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  interval_cases bit <;> simp [slice]

theorem advanceBlockToken_high (token : BitVec 64) (active : Fin 8) :
    slice (advanceBlockToken token active) 4 60 = slice token 4 60 := by
  rw [advanceBlockToken,nextBlock_small]
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  interval_cases bit <;> simp [slice]

/-- On a valid block token, replacing the low nibble is ordinary no-overflow increment. -/
theorem advanceBlockToken_increment (token : BitVec 64) (active : Fin 8)
    (low : token.toNat % 16 = active.val) :
    (advanceBlockToken token active).toNat = token.toNat+1 := by
  have lowWord := congrArg BitVec.toNat (advanceBlockToken_low token active)
  have highWord := congrArg BitVec.toNat (advanceBlockToken_high token active)
  rw [slice_toNat _ 0 4 (by decide)] at lowWord
  rw [slice_toNat _ 4 60 (by decide),slice_toNat _ 4 60 (by decide)] at highWord
  simp only [Nat.pow_zero,Nat.div_one,BitVec.toNat_ofNat] at lowWord
  have oldBound := token.isLt
  have newBound := (advanceBlockToken token active).isLt
  have activeBound := active.isLt
  have small : active.val+1 < 2^64 := by omega
  have oldQuot : token.toNat/2^4 < 2^60 := by omega
  have newQuot : (advanceBlockToken token active).toNat/2^4 < 2^60 := by omega
  rw [Nat.mod_eq_of_lt small] at lowWord
  rw [Nat.mod_eq_of_lt oldQuot,Nat.mod_eq_of_lt newQuot] at highWord
  omega

end RCSModel.XMSS.Production
