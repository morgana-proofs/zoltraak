module

public import RCSModel.Recursive.ComponentsBits
public import RCSModel.XMSS.AffineBits
public import RCSModel.XMSS.LoopAdditions
public import Mathlib.Data.List.Indexes

/-! Bit-range ports decode to actual bounded machine words. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open RCSModel.XMSS

def sliceFrame {wires : Nat} (frame : Frame wires) (start count : Nat) : Frame 64 :=
  fun i => if h : i.val < count ∧ start+i.val < wires then frame ⟨start+i.val,h.2⟩ else 0

def sliceWord {wires : Nat} (frame : Frame wires) (start count : Nat) : UInt64 :=
  packedFrame (sliceFrame frame start count)

theorem sliceWord_bound {wires} (frame : Frame wires) (start count : Nat) (fits : count ≤ 64) :
    (sliceWord frame start count).toNat < 2^count := by
  apply packedFrame_bound _ fits
  intro i high
  simp [sliceFrame, show ¬i.val < count by omega]

def readFrame {wires} (frame : Frame wires) (column : Nat) : F128 :=
  if h : column < wires then frame.toField ⟨column,h⟩ else 0

theorem mapIdx_ofFn {α β : Type} {n : Nat} (f : Fin n → α) (g : Nat → α → β) :
    (List.ofFn f).mapIdx g = List.ofFn (fun i : Fin n => g i.val (f i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_mapIdx, List.getElem_ofFn]

theorem bitRange_evaluation {wires} (frame : Frame wires) (start count : Nat)
    (bounded : start+count ≤ wires) :
    evalWord (bitRange start count) frame.toField =
      ∑ i : Fin count, basis i.val * readFrame frame (start+i.val) := by
  rw [bitRange, affine_port_evaluation]
  change (((Array.ofFn fun i : Fin count => (⟨false,#[start+i.val]⟩ : BitForm)).toList.zipIdx).map
    (fun (form,bit) => basis bit * embedF2 (evalBitForm form frame))).sum = _
  rw [← List.mapIdx_eq_zipIdx_map (f := fun bit form =>
    basis bit * embedF2 (evalBitForm form frame))]
  rw [Array.toList_ofFn, mapIdx_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  have inside : start+i.val < wires := by
    have hi : i.val < count := by simpa using i.isLt
    omega
  have singleton := singleton_eval ⟨start+i.val,inside⟩ frame false
  have equation : evalBitForm ⟨false,#[start+i.val]⟩ frame = frame ⟨start+i.val,inside⟩ := by
    simpa [evalBitForm, AffineMatrix.eval, Matrix.mulVec, dotProduct] using singleton
  rw [equation]
  simp [readFrame, inside, frame_embed]

theorem sum_prefix {count : Nat} (fits : count ≤ 64) (f : Nat → F128) :
    (∑ i : Fin 64, if i.val < count then f i.val else 0) = ∑ i : Fin count, f i.val := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun i _ => (⟨i.val, lt_of_lt_of_le i.isLt fits⟩ : Fin 64))
  · intro i _
    simp [i.isLt]
  · intro a _ b _ equal
    exact Fin.ext (congrArg (fun x : Fin 64 => x.val) equal)
  · intro j hj
    have h : j.val < count := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val,h⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    rfl

/-- A partial-range port's field projection is the encoding of its bounded
UInt64 word, on every frame, without assumptions about its other constraints. -/
theorem bitRange_sliceWord {wires} (frame : Frame wires) (start count : Nat)
    (fits : count ≤ 64) (bounded : start+count ≤ wires) :
    evalWord (bitRange start count) frame.toField = word_to_F128 (sliceWord frame start count) := by
  rw [bitRange_evaluation frame start count bounded, sliceWord, packedFrame_projection]
  have expanded : (∑ i : Fin 64, basis i.val * (sliceFrame frame start count).toField i) =
      ∑ i : Fin 64, if i.val < count then basis i.val * readFrame frame (start+i.val) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val < count
    · have inside : start+i.val < wires := by omega
      simp [sliceFrame, Frame.toField, readFrame, h, inside]
    · simp [sliceFrame, Frame.toField, h]
  rw [expanded, sum_prefix fits (fun i => basis i * readFrame frame (start+i))]

theorem sliceWord_testBit {wires} (frame : Frame wires) (start count : Nat)
    (fits : count ≤ 64) (bounded : start+count ≤ wires) (i : Fin count) :
    (sliceWord frame start count).toNat.testBit i.val =
      decide (frame ⟨start+i.val, by omega⟩ ≠ 0) := by
  change (packedBits (fun bit => decide (sliceFrame frame start count bit ≠ 0))).toBitVec.getLsb
    ⟨i.val, lt_of_lt_of_le i.isLt fits⟩ = _
  rw [packedBits_getLsb]
  simp [sliceFrame, i.isLt, show start+i.val < wires by omega]

theorem wordBitForm_sliceWord {wires} (frame : Frame wires) (start width : Nat)
    (fits : width ≤ 64) (bounded : start+width ≤ wires) (i : Nat) (hi : i < width) :
    evalBitForm (wordBitForm start width i) frame =
      bitField ((sliceWord frame start width).toNat.testBit i) := by
  have inside : start+i < wires := by omega
  have singleton := singleton_eval ⟨start+i,inside⟩ frame false
  have equation : evalBitForm ⟨false,#[start+i]⟩ frame = frame ⟨start+i,inside⟩ := by
    simpa [evalBitForm, AffineMatrix.eval, Matrix.mulVec, dotProduct] using singleton
  rw [wordBitForm, if_pos hi, equation]
  rw [sliceWord_testBit frame start width fits bounded ⟨i,hi⟩]
  have embed : ∀ value : ZMod 2, value = bitField (decide (value ≠ 0)) := by decide
  exact embed _

theorem constantBitForm_eval {wires} (frame : Frame wires) (value i : Nat) :
    evalBitForm (constantBitForm value i) frame = bitField (value.testBit i) := by
  cases h : value.testBit i <;>
    simp [evalBitForm, constantBitForm, BitForm.linear, BitForm.affineConstant, bitField, h]


end RCSModel.Recursive.Components
