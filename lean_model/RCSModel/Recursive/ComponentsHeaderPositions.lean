module

public import RCSModel.Recursive.ComponentsHeaderCursors
public import RCSModel.XMSS.WordPorts
public import Mathlib.Algebra.BigOperators.Fin

/-! The row index occupies bits 16 through 47 of a serialization cursor. The
zero checks on the high half of the actual mixed frame justify this integer
interpretation of the native-field multiplication in the header row. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

def rowCursor (row : UInt64) (offset : Nat) : UInt64 :=
  (headerRowsSection+offset).toUInt64 ^^^ (row.toNat <<< 16).toUInt64

private theorem shiftedWord (row : UInt64) (bounded : row.toNat < 2^32) :
    word_to_F128 (row.toNat <<< 16).toUInt64 =
      ∑ i : Fin 32, if row.toNat.testBit i.val then basis (16+i.val) else 0 := by
  let f (i : Fin 64) := if 16 ≤ i.val ∧ row.toNat.testBit (i.val-16) = true then basis i.val else 0
  have term (i : Fin 64) : (if (row.toNat <<< 16).toUInt64.toBitVec.getLsb i then basis i.val else 0) = f i := by
    change (if ((row.toNat <<< 16) % 2^64).testBit i.val then basis i.val else 0) = _
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    simp [f,i.isLt]
  have low (i : Fin 16) : f (Fin.castAdd 48 i) = 0 := by
    simp [f,not_le.mpr i.isLt]
  have middle (i : Fin 32) : f (Fin.natAdd 16 (Fin.castAdd 16 i)) =
      if row.toNat.testBit i.val then basis (16+i.val) else 0 := by simp [f]
  have high (i : Fin 16) : f (Fin.natAdd 16 (Fin.natAdd 32 i)) = 0 := by
    have zero := Nat.testBit_lt_two_pow (lt_of_lt_of_le bounded
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 32 ≤ 32+i.val by omega)))
    simp [f,zero]
  rw [word_projection]
  simp only [term]
  rw [Fin.sum_univ_add (a := 16) (b := 48) f,
    Fin.sum_univ_add (a := 32) (b := 16) (fun i ↦ f (Fin.natAdd 16 i))]
  simp only [low,middle,high,Finset.sum_const_zero,zero_add,add_zero]

private theorem shiftedPrefix {component : R1cs} (frame : Frame (64*component.witnessWords))
    (word : Nat) (early : word < 2) (fits : 2 ≤ component.witnessWords)
    (zero : ZeroSlice component (64*word+32) 32)
    (holds : (component.toConcrete bus).boolean.Holds frame) :
    (∑ i : Fin 64, coefficient (shift16Basis i,0) * readNative 2 (wordsOfFrame frame) (64*word+i.val)) =
      word_to_F128 ((sliceWord frame (64*word) 32).toNat <<< 16).toUInt64 := by
  let term (i : Fin 64) := coefficient (shift16Basis i,0) * readNative 2 (wordsOfFrame frame) (64*word+i.val)
  have lower (i : Fin 32) : term (Fin.castAdd 32 i) =
      if (sliceWord frame (64*word) 32).toNat.testBit i.val then basis (16+i.val) else 0 := by
    rw [sliceWord_testBit frame (64*word) 32 (by decide) (by omega) i]
    dsimp only [term,Fin.val_castAdd]
    rw [readNative_frame_bit frame 2 _ (by omega) (by omega), coefficient_base]
    have small : i.val < 48 := by omega
    by_cases h : frame ⟨64*word+i.val,by omega⟩ = 0 <;> simp [Frame.toField,shift16Basis,basis,small,h]
  have upper (i : Fin 32) : term (Fin.natAdd 32 i) = 0 := by
    dsimp only [term,Fin.val_natAdd]
    rw [readNative_frame_bit frame 2 _ (by omega) (by omega)]
    have h := zero.zero frame holds i (by omega)
    simp only [Nat.add_assoc] at h
    simp [Frame.toField,h]
  rw [shiftedWord _ (sliceWord_bound _ _ _ (by decide))]
  change ∑ i : Fin 64, term i = _
  rw [Fin.sum_univ_add (a := 32) (b := 32) term]
  simp only [lower,upper,Finset.sum_const_zero,add_zero]

/-- A checked native cursor equation fixes its physical output column, even
when the other native and Boolean columns contain adversarial data. -/
theorem cursor_equation_word {component : R1cs} (frame : Frame (64*component.witnessWords))
    (bitHolds : (component.toConcrete bus).boolean.Holds frame)
    (nativeHolds : (component.toConcrete bus).field.Holds frame.toField)
    (prefixWords : component.bitWords = 2) (fits : 2 ≤ component.witnessWords)
    (word output offset : Nat) (early : word < 2) (outNative : 2 ≤ output)
    (zero : ZeroSlice component (64*word+32) 32)
    (rule : NativeRule component {} {} (headerCursorForm word output offset)) :
    evalWord (.witness output) frame.toField = word_to_F128 (rowCursor (sliceWord frame (64*word) 32) offset) := by
  let words := wordsOfFrame frame
  have eq := rule.equation frame nativeHolds
  rw [prefixWords] at eq
  have empty : nativeFormValue 2 words {} = 0 := by simp [nativeFormValue,show coefficient (0,0) = 0 from rfl]
  change nativeFormValue 2 words {} * nativeFormValue 2 words {} = _ at eq
  rw [empty,zero_mul] at eq
  have expanded : nativeFormValue 2 words (headerCursorForm word output offset) =
      (∑ i : Fin 64, coefficient (shift16Basis i,0)*readNative 2 words (64*word+i.val)) +
        readNative 0 words output + word_to_F128 (headerRowsSection+offset).toUInt64 := by
    have col : 126+output = 64*2+output-2 := by omega
    simp only [nativeFormValue,headerCursorForm,Array.toList_append,Array.toList_ofFn,
      show (#[(126+output,((1,0) : Nat × Nat))]).toList = [(126+output,(1,0))] from rfl,
      List.map_append,List.map_ofFn,List.sum_append,List.map_singleton,List.sum_singleton,List.sum_ofFn,
      Function.comp_def,show coefficient (1,0) = 1 from rfl,one_mul,col,
      readNative_physical_word words 2 output outNative,coefficient_base]
  rw [expanded,shiftedPrefix frame word early fits zero bitHolds] at eq
  rw [witnessWord_nativeRead,rowCursor,word_xor]
  have zeroEq := eq.symm
  rw [show ∀ a b c : F128, a+b+c=b+(c+a) by intros; ac_rfl] at zeroEq
  exact CharTwo.add_eq_zero.mp zeroEq

end RCSModel.Recursive.Components
