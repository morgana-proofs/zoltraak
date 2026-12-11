module

public import RCSModel.XMSS.BitFormOps
public import RCSModel.XMSS.AddRows

/-! Sparse coefficient certificates for affine words with different padded lengths. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

theorem affineWord_bit_default {wires} (bits : Array BitForm) (frame : Frame wires)
    (_fits : bits.size ≤ 64) (bit : Fin 64) :
    (affineWord bits frame).toBitVec.getLsb bit =
      decide (evalBitForm (bits.getD bit.val {}) frame ≠ 0) := by
  by_cases inside : bit.val < bits.size
  · rw [affineWord_getLsb bits frame bit inside]
    simp [Array.getD_eq_getD_getElem?,inside]
  · rw [affineWord_padding_bit bits frame bit (by omega)]
    simp [Array.getD_eq_getD_getElem?,inside,evalBitForm_zero]

theorem sameAffine_word {wires} (actual expected : Array BitForm) (frame : Frame wires)
    (actualFits : actual.size ≤ 64) (expectedFits : expected.size ≤ 64)
    (coefficients : ∀ bit : Fin 64, sameForm (actual.getD bit.val {}) (expected.getD bit.val {}) = true) :
    affineWord actual frame = affineWord expected frame := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  let bit : Fin 64 := ⟨index,bound⟩
  change (affineWord actual frame).toBitVec.getLsb bit = (affineWord expected frame).toBitVec.getLsb bit
  rw [affineWord_bit_default actual frame actualFits bit,
    affineWord_bit_default expected frame expectedFits bit,
    sameForm_eval _ _ (coefficients bit) frame]

structure CheckedAffineWord (actual : PortWord) (expected : Array BitForm) : Type where
  bits : Array BitForm
  shape : actual = .affine bits
  actualFits : bits.size ≤ 64
  expectedFits : expected.size ≤ 64
  coefficients : ∀ bit : Fin 64, sameForm (bits.getD bit.val {}) (expected.getD bit.val {}) = true

def checkAffineWord (actual : PortWord) (expected : Array BitForm) :
    Except String (CheckedAffineWord actual expected) :=
  match actual with
  | .affine bits =>
    if fits : bits.size ≤ 64 ∧ expected.size ≤ 64 then
      if coefficients : ∀ bit : Fin 64, sameForm (bits.getD bit.val {}) (expected.getD bit.val {}) = true then
        .ok ⟨bits,rfl,fits.1,fits.2,coefficients⟩
      else .error "affine word coefficients differ from semantic description"
    else .error "affine word exceeds64 bits"
  | _ => .error "expected an affine word"

theorem CheckedAffineWord.evaluation {actual expected} (certificate : CheckedAffineWord actual expected)
    {wires} (frame : Frame wires) :
    evalWord actual frame.toField = word_to_F128 (affineWord expected frame) := by
  rw [certificate.shape,affine_port_word certificate.bits frame certificate.actualFits,
    sameAffine_word certificate.bits expected frame certificate.actualFits certificate.expectedFits certificate.coefficients]

end RCSModel.XMSS.Production
