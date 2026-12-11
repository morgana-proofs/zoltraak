module

public import RCSModel.XMSS.WotsRouting

/-! Machine-word semantics of the shared nine-chain affine templates. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def positionForms (ordinal : Fin 9) : Array BitForm := Array.ofFn (chainPositionForm ordinal)

theorem digitMask_bit (active : Fin 8) (ordinal : Fin 9) (bit : Fin 2) :
    (digitMaskTable active).toBitVec.getLsb ⟨2*ordinal.val+bit.val,by omega⟩ =
      decide (ordinal.val < blockCount active) := by
  revert active ordinal bit
  decide

theorem chainPosition_evaluation {wires} (frame : Frame wires) (fits : 640 ≤ wires)
    (active : Fin 8)
    (selectors : ∀ index : Fin 8, frame ⟨512+index.val,by omega⟩ = if index=active then 1 else 0)
    (ordinal : Fin 9) (bit : Fin 2) :
    evalBitForm (chainPositionForm ordinal bit) frame =
      frame ⟨576+2*ordinal.val+bit.val,by omega⟩+1+bitField (decide (ordinal.val < blockCount active)) := by
  rw [chainPositionForm,evalBitForm_xor,evalBitForm_single frame _ (by omega) true,
    lookupForm_evaluation frame (by omega) active selectors,digitMask_bit]
  rfl

private theorem position_enabled (digit : ZMod 2) : digit+1+bitField true = digit := by
  revert digit
  decide

private theorem position_disabled (digit : ZMod 2) :
    decide (digit+1+bitField false=0) = !decide (digit=0) := by
  revert digit
  decide

/-- A disabled chain's two position bits are complemented; its digit mask is zero. -/
theorem chainPosition_view {words} (frame : Frame (64*words)) (fits : 10 ≤ words)
    (active : Fin 8)
    (selectors : ∀ index : Fin 8, frame ⟨512+index.val,by omega⟩ = if index=active then 1 else 0)
    (ordinal : Fin 9) :
    (affineWord (positionForms ordinal) frame).toBitVec =
      (sliceWord frame (576+2*ordinal.val) 2).toBitVec ^^^
        (if ordinal.val < blockCount active then 0 else 3) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  rw [affineWord_getLsbD (positionForms ordinal) frame (by simp [positionForms]) ⟨bit,bound⟩]
  by_cases enabled : ordinal.val < blockCount active
  · interval_cases bit <;>
      simp (disch := omega) [positionForms,chainPosition_evaluation frame (by omega) active selectors,
        position_enabled,enabled,sliceWord_getElem]
  · interval_cases bit <;>
      simp (disch := omega) [positionForms,chainPosition_evaluation frame (by omega) active selectors,
        position_disabled,enabled,sliceWord_getElem]

/-- Chain IDs are4 XOR the position encoded by the same two affine bits. -/
theorem chainTarget_view {wires} (frame : Frame wires) (ordinal : Fin 9) :
    (affineWord (chainTargetForms ordinal) frame).toBitVec =
      4 ^^^ (affineWord (positionForms ordinal) frame).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  rw [affineWord_getLsbD (chainTargetForms ordinal) frame (by simp [chainTargetForms]) ⟨bit,bound⟩]
  interval_cases bit <;>
    simp [chainTargetForms,positionForms,affineWord_getElem,evalBitForm_constant]

/-- Every chain context preserves the input context and inserts its selected
ordinal and the same position used by the target-ID map. -/
theorem wotsChainContext_view {words} (frame : Frame (64*words)) (fits : 10 ≤ words)
    (active : Fin 8)
    (selectors : ∀ index : Fin 8, frame ⟨512+index.val,by omega⟩ = if index=active then 1 else 0)
    (ordinal : Fin 9) :
    (affineWord (wotsChainContextForms ordinal) frame).toBitVec =
      (packedFrame (frameWord frame ⟨3,by omega⟩)).toBitVec ^^^
        (ordinalTable ordinal active).toBitVec ^^^
          ((affineWord (positionForms ordinal) frame).toBitVec <<< 39) := by
  have positionBit (index : Nat) (inside : index < 64) :
      (affineWord (positionForms ordinal) frame).toBitVec[index] =
        if low : index < 2 then decide (evalBitForm (chainPositionForm ordinal ⟨index,low⟩) frame ≠ 0) else false := by
    simpa only [positionForms,Array.size_ofFn,Array.getElem_ofFn] using
      affineWord_getElem (positionForms ordinal) frame (by simp [positionForms]) index inside
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  rw [affineWord_getLsbD (wotsChainContextForms ordinal) frame
    (by simp [wotsChainContextForms]) ⟨bit,bound⟩]
  interval_cases bit <;>
    simp (disch := omega) [wotsChainContextForms,evalBitForm_xor,
      evalBitForm_single,evalBitForm_zero,lookupForm_evaluation frame (by omega) active selectors,
      nonzero_add,bitField_nonzero_eq,frameWord_getElem,positionBit,-decide_not]

end RCSModel.XMSS.Production
