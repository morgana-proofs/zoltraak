module

public import RCSModel.Extraction.PermCS

@[expose] public section
namespace RCSModel.Extraction.PermCS

open RCSModel.R1CSKeccakPermCS LeanVM.Parameters Polynomial

private theorem quotient_sum {α : Type} (s : Finset α) (f : α → F64) :
    BF64.toQuot (∑ i ∈ s, f i) = ∑ i ∈ s, BF64.toQuot (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s fresh ih =>
    rw [Finset.sum_insert fresh, Finset.sum_insert fresh, BF64.toQuot_add, ih]

private theorem monomial_word (i : Fin 64) :
    BF64.toPolyBF64 (word_to_F64 (2^i.val).toUInt64) = X^i.val := by
  unfold BF64.toPolyBF64
  change (∑ j : Fin 64, if (BitVec.ofNat 64 (2^i.val)).getLsb j then X^j.val else 0) = _
  have bits (j : Fin 64) : (BitVec.ofNat 64 (2^i.val)).getLsb j = decide (j = i) := by
    simp only [BitVec.getLsb, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, j.isLt,
      decide_true, Bool.true_and, Nat.testBit_two_pow]
    simp [Fin.ext_iff, eq_comm]
  simp only [bits, decide_eq_true_eq]
  simp

set_option maxHeartbeats 1000000 in
/-- Polynomial-basis bit projection of one complete Rust witness word. -/
theorem word_projection (word : UInt64) :
    word_to_F128 word = ∑ i : Fin 64,
      if word.toBitVec.getLsb i then basis i.val else 0 := by
  have base : word_to_F64 word = ∑ i : Fin 64,
      if word.toBitVec.getLsb i then word_to_F64 (2^i.val).toUInt64 else 0 := by
    apply BF64.toQuot_injective
    rw [quotient_sum]
    simp only [apply_ite, BF64.toQuot_zero]
    simp only [BF64.toQuot]
    change (AdjoinRoot.mk BF64.basePoly) (∑ i : Fin 64,
      if word.toBitVec.getLsb i then X^i.val else 0) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all only [monomial_word, map_zero]
  change (algebraMap F64 F128) (word_to_F64 word) = _
  rw [base, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all [basis, word_to_F128]

/-- The word basis used in the component matrices is the same polynomial
basis used by the verifier's six packing coordinates. -/
theorem basis_eq_gen_pow (i : Fin 64) : basis i.val = LeanVM.Protocol.Verifier.gen ^ i.val := by
  let g := word_to_F64 (2 : Nat).toUInt64
  change (algebraMap F64 F128) (word_to_F64 (2^i.val).toUInt64) =
    (algebraMap F64 F128 g)^i.val
  rw [← map_pow]
  apply congrArg (algebraMap F64 F128)
  apply BF64.toQuot_injective
  rw [BF64.toQuot_npow]
  have hg : BF64.toPolyBF64 g = X := by
    simpa only [g,Fin.val_one, pow_one] using monomial_word (1 : Fin 64)
  change AdjoinRoot.mk _ (BF64.toPolyBF64 _) = (AdjoinRoot.mk _ (BF64.toPolyBF64 g))^i.val
  rw [hg,monomial_word i,map_pow]

/-- Multiplying a packed word by a native coefficient commutes with its bit
projection. This is coefficient multiplication in F128, not a Boolean gate. -/
theorem weighted_word_projection (value : F128) (word : UInt64) :
    value * word_to_F128 word = ∑ i : Fin 64,
      (value * basis i.val) * (if word.toBitVec.getLsb i then 1 else 0) := by
  rw [word_projection, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

/-- The bit frame induced by one physical machine word. -/
def wordFrame (word : UInt64) : Frame 64 :=
  fun i => if word.toBitVec.getLsb i then 1 else 0

theorem wordFrame_toField (word : UInt64) (i : Fin 64) :
    Frame.toField (wordFrame word) i = if word.toBitVec.getLsb i then 1 else 0 := by
  simp only [Frame.toField, wordFrame]
  split <;> simp_all

/-- The complete-word port projection agrees with the concrete model's shared
Boolean frame embedding; no independent native witness is introduced. -/
theorem word_frame_projection (word : UInt64) :
    word_to_F128 word = ∑ i : Fin 64, basis i.val * Frame.toField (wordFrame word) i := by
  rw [word_projection]
  apply Finset.sum_congr rfl
  intro i _
  rw [wordFrame_toField]
  split <;> simp_all

/-- A compressed native-suffix term is placed at the physical bit columns of
that word, after the Boolean-word prefix, with the expected basis coefficient. -/
theorem native_suffix_coefficient (bitWords offset : Nat) (value : Coefficient) (i : Fin 64) :
    NativeForm.linear { terms := #[(64*bitWords + offset, value)] } bitWords
      (64*(bitWords + offset) + i.val) = coefficient value * basis i.val := by
  have lower : ¬64*bitWords + offset < 64*bitWords := by omega
  have source : bitWords + (64*bitWords + offset) - 64*bitWords = bitWords + offset := by omega
  have div : (64*(bitWords + offset) + i.val) / 64 = bitWords + offset := by omega
  have mod : (64*(bitWords + offset) + i.val) % 64 = i.val := by omega
  simp [NativeForm.linear, lower, source, div, mod]

/-- A whole affine native row, including its constant, has the same value on
machine words and on their shared polynomial-basis Boolean coordinates. -/
theorem affine_row_projection (constant : Coefficient)
    (terms : List (UInt64 × Coefficient)) :
    coefficient constant + (terms.map fun (word, value) =>
      coefficient value * word_to_F128 word).sum =
    coefficient constant + (terms.map fun (word, value) =>
      ∑ i : Fin 64, (coefficient value * basis i.val) *
        (if word.toBitVec.getLsb i then 1 else 0)).sum := by
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro term _
  exact weighted_word_projection (coefficient term.2) term.1

/-- The word-to-bit lowering of an affine matrix, before flattening its
product-shaped column index into physical component bit offsets. -/
def wordBitsMatrix {Row : Type} {words : Nat}
    (matrix : AffineMatrix Row (Fin words) F128) :
    AffineMatrix Row (Fin words × Fin 64) F128 where
  linear row column := matrix.linear row column.1 * basis column.2.val
  constant := matrix.constant

/-- Whole affine matrices commute with native-word bit projection, including
their constants and arbitrary extension-field coefficients. -/
theorem wordBitsMatrix_commutes {Row : Type} {words : Nat}
    (matrix : AffineMatrix Row (Fin words) F128) (values : Fin words → UInt64) :
    (wordBitsMatrix matrix).eval (fun column =>
      Frame.toField (wordFrame (values column.1)) column.2) =
    matrix.eval (fun column => word_to_F128 (values column)) := by
  funext row
  change (∑ column : Fin words × Fin 64,
      (matrix.linear row column.1 * basis column.2.val) *
        Frame.toField (wordFrame (values column.1)) column.2) + matrix.constant row =
    (∑ column : Fin words, matrix.linear row column * word_to_F128 (values column)) +
      matrix.constant row
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro column _
  rw [word_frame_projection, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro bit _
  exact mul_assoc _ _ _

end RCSModel.Extraction.PermCS
