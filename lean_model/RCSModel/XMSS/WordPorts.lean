module

public import RCSModel.XMSS.BooleanRows
public import RCSModel.XMSS.Bindings
public import RCSModel.Extraction.FrameWords

/-! Complete-word port semantics for arbitrary bit frames. -/

set_option maxRecDepth 4096
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def frameWord {words : Nat} (frame : Frame (64*words)) (source : Fin words) : Frame 64 :=
  fun bit => frame ⟨64*source.val+bit.val, by omega⟩

/-- Reconstructing a physical word recovers every original Boolean coordinate. -/
theorem frameWord_bits {words : Nat} (frame : Frame (64*words))
    (source : Fin words) (bit : Fin 64) :
    bitField ((packedFrame (frameWord frame source)).toBitVec.getLsb bit) =
      frame ⟨64*source.val+bit.val, by omega⟩ := by
  rw [packedFrame, packedBits_getLsb]
  change bitField (decide (frame ⟨64*source.val+bit.val, by omega⟩ ≠ 0)) = _
  have cases : ∀ value : ZMod 2, value = 0 ∨ value = 1 := by decide
  rcases cases (frame ⟨64*source.val+bit.val, by omega⟩) with h | h <;>
    simp [h, bitField]

/-- Polynomial-basis word embedding carries machine-word XOR to field addition. -/
theorem word_xor (a b : UInt64) :
    word_to_F128 (a ^^^ b) = word_to_F128 a + word_to_F128 b := by
  change (algebraMap F64 F128) (word_to_F64 (a ^^^ b)) =
    (algebraMap F64 F128) (word_to_F64 a) + (algebraMap F64 F128) (word_to_F64 b)
  rw [← map_add]
  rfl

/-- A complete-word port reads exactly the64 Boolean coordinates of its physical word. -/
theorem witness_port_evaluation {words : Nat} (frame : Frame (64*words)) (source : Fin words) :
    evalWord (.witness source.val) frame.toField =
      word_to_F128 (packedFrame (frameWord frame source)) := by
  rw [packedFrame_projection]
  unfold evalWord
  simp only [PortWord.linear, PortWord.affineConstant, add_zero]
  let positions : Fin words × Fin 64 ≃ Fin (64*words) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm words 64))
  rw [← positions.sum_comp]
  rw [Fintype.sum_prod_type]
  have value (word : Fin words) (bit : Fin 64) :
      (positions (word,bit)).val = 64*word.val+bit.val := by
    change bit.val+64*word.val = 64*word.val+bit.val
    omega
  simp_rw [value]
  have divide (word : Fin words) (bit : Fin 64) : (64*word.val+bit.val)/64 = word.val := by omega
  have modulus (word : Fin words) (bit : Fin 64) : (64*word.val+bit.val)%64 = bit.val := by omega
  simp only [divide, modulus]
  simp_rw [← Fin.ext_iff]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro bit _
  have index : positions (source,bit) = ⟨64*source.val+bit.val, by omega⟩ :=
    Fin.ext (value source bit)
  by_cases zero : frame ⟨64*source.val+bit.val, by omega⟩ = 0 <;>
    simp [frameWord, Frame.toField, index, zero]

end RCSModel.XMSS.Production
