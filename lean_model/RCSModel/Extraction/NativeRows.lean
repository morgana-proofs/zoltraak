module

public import RCSModel.Extraction.NativeAgreement
public import RCSModel.Extraction.FrameWords
import Mathlib.Logic.Equiv.Fin.Basic

/-! Native gates read a mixture of single bits and whole words. The two reads
here are taken from one word vector. They evaluate the exported all-bit affine
matrix, including repeated sparse terms and coefficients in either field limb. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS

open RCSModel.R1CSKeccakPermCS

def physicalBit {words : Nat} (w : Fin words → UInt64) (i : Nat) : ZMod 2 :=
  if h : i/64 < words then wordFrame (w ⟨i/64,h⟩) ⟨i%64,Nat.mod_lt _ (by decide)⟩ else 0

def frameOfWords {words : Nat} (w : Fin words → UInt64) : Frame (64*words) :=
  fun i ↦ physicalBit w i

/-- Inverse conversion. An arbitrary satisfying bit frame supplies both the bit
prefix and the native-word suffix used by the compressed matrix. -/
def wordsOfFrame {words : Nat} (z : Frame (64*words)) (i : Fin words) : UInt64 :=
  packedFrame fun j ↦ z ⟨64*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩

theorem frameOfWords_wordsOfFrame {words : Nat} (z : Frame (64*words)) :
    frameOfWords (wordsOfFrame z) = z := by
  funext c
  have hc := c.isLt
  have word : c.val/64 < words := by omega
  unfold frameOfWords physicalBit
  rw [dite_eq_left word]
  simp only [wordFrame,wordsOfFrame,packedFrame,packedBits_getLsb]
  have idx : 64*(c.val/64)+c.val%64 = c.val := by omega
  have point : (⟨64*(c.val/64)+c.val%64, by omega⟩ : Fin (64*words)) = c := Fin.ext idx
  simp only [point,decide_eq_true_eq]
  have binary (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  rcases binary (z c) with zero | one
  · simp [zero]
  · simp [one]

def readNative {words : Nat} (prefixWords : Nat) (w : Fin words → UInt64) (column : Nat) : F128 :=
  if column < 64*prefixWords then
    if physicalBit w column = 0 then 0 else 1
  else
    let i := prefixWords+column-64*prefixWords
    if h : i < words then word_to_F128 (w ⟨i,h⟩) else 0

private def physicalIndex {words : Nat} : Fin words × Fin 64 ≃ Fin (64*words) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm words 64))

private theorem physicalIndex_val {words : Nat} (i : Fin words) (j : Fin 64) :
    (physicalIndex (i,j)).val = j.val+64*i.val := rfl

theorem nativeWord {words : Nat} (w : Fin words → UInt64) (word : Nat) (coef : F128) :
    (∑ col : Fin (64*words),
      (if col.val/64 = word then coef*basis (col.val%64) else 0) *
        (frameOfWords w).toField col) =
    coef * (if h : word < words then word_to_F128 (w ⟨word,h⟩) else 0) := by
  rw [← Equiv.sum_comp physicalIndex, Fintype.sum_prod_type]
  have terms (i : Fin words) (j : Fin 64) :
      (physicalIndex (i,j)).val/64 = i.val ∧ (physicalIndex (i,j)).val%64 = j.val := by
    rw [physicalIndex_val]
    constructor <;> omega
  simp only [Frame.toField,frameOfWords,physicalBit,(terms _ _).1,(terms _ _).2,dite_eq_left (Fin.isLt _)]
  by_cases fits : word < words
  · let selected : Fin words := ⟨word,fits⟩
    rw [Finset.sum_eq_single selected]
    · simp only [selected, dite_eq_left fits, ite_true]
      rw [weighted_word_projection]
      apply Finset.sum_congr rfl
      intro i _
      change (_*basis i.val) * (wordFrame (w selected)).toField i = _
      rw [wordFrame_toField]
    · intro other _ different
      have differentValue : other.val ≠ word := fun h ↦ different (Fin.ext h)
      simp [differentValue]
    · simp
  · simp only [dite_eq_right fits, mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    have different : i.val ≠ word := fun eq ↦ fits (eq ▸ i.isLt)
    simp [different]

theorem nativeBit {words : Nat} (w : Fin words → UInt64) (bit : Nat) (c : F128) :
    (∑ col : Fin (64*words), (if col.val = bit then c else 0)*(frameOfWords w).toField col) =
      c * (if physicalBit w bit = 0 then 0 else 1) := by
  by_cases h : bit < 64*words
  · let i : Fin (64*words) := ⟨bit,h⟩
    rw [Finset.sum_eq_single i]
    · by_cases v : physicalBit w bit = 0 <;> simp [i, Frame.toField,frameOfWords,v]
    · intro j _ different
      have ne : j.val ≠ bit := fun eq ↦ different (Fin.ext eq)
      simp [ne]
    · simp
  · have div : ¬ bit/64 < words := by omega
    simp only [physicalBit,dite_eq_right div,ite_true,mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    have ne : j.val ≠ bit := fun eq ↦ h (eq ▸ j.isLt)
    simp [ne]

/-- Every source-native affine form commutes with the verifier's compressed
column numbering. This identity also holds for source indices outside the frame
when reads there are extended by zero. -/
theorem nativeForm_eval {words : Nat} (form : NativeForm) (prefixWords : Nat) (w : Fin words → UInt64) :
    (∑ col : Fin (64*words), form.linear prefixWords col.val * (frameOfWords w).toField col) =
      (form.terms.toList.map fun (column,value) ↦ coefficient value * readNative prefixWords w column).sum := by
  unfold NativeForm.linear
  induction form.terms.toList with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨column,value⟩
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ih]
    by_cases bit : column < 64*prefixWords
    · simp only [readNative,bit,ite_true,nativeBit]
    · simp only [readNative,bit,ite_false,nativeWord]

theorem nativeMatrix_eval_words (c : R1cs) (side : Nat) (w : Fin c.witnessWords → UInt64)
    (r : Fin c.native.size) :
    (c.nativeMatrix side).eval (frameOfWords w).toField r =
      (((c.native[r]).getD side {}).terms.toList.map fun (column,value) ↦
        coefficient value * readNative c.bitWords w column).sum +
        coefficient (((c.native[r]).getD side {}).constant) := by
  change (∑ j : Fin (64*c.witnessWords), (((c.native[r]).getD side {}).linear c.bitWords j.val) *
    (frameOfWords w).toField j) + _ = _
  rw [nativeForm_eval]
  rfl

theorem nativeMatrix_eval_frame (c : R1cs) (side : Nat) (z : Frame (64*c.witnessWords))
    (r : Fin c.native.size) :
    (c.nativeMatrix side).eval z.toField r =
      (((c.native[r]).getD side {}).terms.toList.map fun (column,value) ↦
        coefficient value * readNative c.bitWords (wordsOfFrame z) column).sum +
        coefficient (((c.native[r]).getD side {}).constant) := by
  simpa only [frameOfWords_wordsOfFrame] using nativeMatrix_eval_words c side (wordsOfFrame z) r

/-- Value of a single concrete sparse native affine form on the shared word
frame. Its column numbers use the bit prefix and native suffix. -/
def nativeFormValue {n : Nat} (prefixWords : Nat) (w : Fin n → UInt64) (form : NativeForm) : F128 :=
  (form.terms.toList.map (fun (i,v) ↦ coefficient v * readNative prefixWords w i)).sum + coefficient form.constant

/-- A checked descriptor for one actual A/B/C row gives its corresponding
equation on every satisfying frame, including both limbs of its constants. -/
theorem native_row_equation (c : R1cs) (r : Fin c.native.size) (a b d : NativeForm)
    (row : c.native[r] = #[a,b,d]) (z : Frame (64*c.witnessWords))
    (holds : (c.toConcrete bus).field.Holds z.toField) :
    nativeFormValue c.bitWords (wordsOfFrame z) a * nativeFormValue c.bitWords (wordsOfFrame z) b =
      nativeFormValue c.bitWords (wordsOfFrame z) d := by
  have eq := congrFun holds r
  change (c.nativeMatrix 0).eval z.toField r * (c.nativeMatrix 1).eval z.toField r =
    (c.nativeMatrix 2).eval z.toField r at eq
  simp only [nativeMatrix_eval_frame,row] at eq
  exact eq

theorem nativeRow_columns {cfg : ProgramConfig} {c : R1cs} (valid : c.WellFormed cfg)
    (r : Fin c.native.size) (side : Fin 3) :
    ∀ term ∈ ((c.native[r]).getD side.val {}).terms.toList,
      term.1 < 64*c.bitWords+c.witnessWords-c.bitWords := by
  obtain ⟨_,_,_,_,_,_,rows,_⟩ := valid
  simp only [Array.all_eq_true',Bool.and_eq_true,beq_iff_eq] at rows
  have h := rows c.native[r] (Array.getElem_mem r.isLt)
  have fits : side.val < c.native[r].size := by rw [h.1]; exact side.isLt
  have hv := h.2 (c.native[r][side.val]) (Array.getElem_mem fits)
  simp only [NativeForm.valid,Bool.and_eq_true,Array.all_eq_true',decide_eq_true_eq] at hv
  intro term mem
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem fits,Option.getD_some] at mem
  exact (hv.2 term (Array.mem_toList_iff.mp mem)).1.1

namespace NativeAgreement

/-- An absent column is the affine one; each present column uses the shared
frame's appropriate bit or word read. -/
def sparseValue (atColumn : Nat → F128) (e : Entry) : F128 :=
  e.coefficient * e.column.elim 1 atColumn

theorem emit_eval (f : Nat → F128) (id side r : Nat) (c : Option Nat) (v : F128) :
    ((emit id side r c v).map (sparseValue f)).sum = v * c.elim 1 f := by
  by_cases h : v = 0 <;> simp [emit,h,sparseValue]

theorem nativeEntries_eval (c : R1cs) (side id : Nat) (r : Fin c.native.size)
    (z : Frame (64*c.witnessWords)) :
    ((lowerNativeForm id side r.val ((c.native[r]).getD side {})).map
      (sparseValue (readNative c.bitWords (wordsOfFrame z)))).sum =
    (c.nativeMatrix side).eval z.toField r := by
  rw [nativeMatrix_eval_frame]
  simp only [lowerNativeForm,List.map_append,List.sum_append,emit_eval,Option.elim,mul_one]
  rw [add_comm]
  congr 1
  induction ((c.native[r]).getD side {}).terms.toList with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨column,value⟩
    simp [ih,emit_eval]

end NativeAgreement

end RCSModel.Extraction.PermCS
