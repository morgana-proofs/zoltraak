module

public import RCSModel.Extraction.WordLowering

/-! Computable machine words reconstructed from arbitrary Boolean frames. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def packedBits (bits : Fin 64 → Bool) : UInt64 :=
  ⟨(BitVec.ofBoolListLE (List.ofFn bits)).setWidth 64⟩

theorem packedBits_getLsb (bits : Fin 64 → Bool) (i : Fin 64) :
    (packedBits bits).toBitVec.getLsb i = bits i := by
  change ((BitVec.ofBoolListLE (List.ofFn bits)).setWidth 64).getLsbD i.val = bits i
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [i.isLt, ↓reduceDIte, Option.getD_some, decide_true, Bool.true_and]

theorem packedBits_projection (bits : Fin 64 → Bool) :
    word_to_F128 (packedBits bits) = ∑ i : Fin 64, if bits i then basis i.val else 0 := by
  rw [word_projection]
  simp only [packedBits_getLsb]

theorem packedBits_bound (bits : Fin 64 → Bool) {width : Nat} (fits : width ≤ 64)
    (high : ∀ i : Fin 64, width ≤ i.val → bits i = false) :
    (packedBits bits).toNat < 2^width := by
  by_cases full : width = 64
  · subst width
    exact (packedBits bits).toBitVec.isLt
  · apply (BitVec.toNat_lt_iff_getLsbD_eq_false width (by omega)).mpr
    intro k
    by_cases h : width+k < 64
    · have bit := packedBits_getLsb bits ⟨width+k,h⟩
      change (packedBits bits).toBitVec.getLsb ⟨width+k,h⟩ = false
      rw [bit]
      exact high ⟨width+k,h⟩ (by change width ≤ width+k; omega)
    · exact BitVec.getLsbD_of_ge _ _ (by omega)

def packedFrame (frame : Frame 64) : UInt64 := packedBits fun i => decide (frame i ≠ 0)

theorem packedFrame_projection (frame : Frame 64) :
    word_to_F128 (packedFrame frame) = ∑ i : Fin 64, basis i.val * frame.toField i := by
  rw [packedFrame, packedBits_projection]
  apply Finset.sum_congr rfl
  intro i _
  by_cases zero : frame i = 0 <;> simp [Frame.toField, zero]

theorem packedFrame_bound (frame : Frame 64) {width : Nat} (fits : width ≤ 64)
    (high : ∀ i : Fin 64, width ≤ i.val → frame i = 0) :
    (packedFrame frame).toNat < 2^width := by
  apply packedBits_bound _ fits
  intro i hi
  simp [high i hi]

end RCSModel.Extraction.PermCS
