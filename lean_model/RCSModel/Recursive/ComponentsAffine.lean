module

public import RCSModel.Recursive.ComponentsSlices

/-! General affine-word bit semantics used to classify messages in a trace. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open RCSModel.XMSS

def affineFrame {wires} (bits : Array BitForm) (frame : Frame wires) : Frame 64 :=
  fun i => if h : i.val < bits.size then evalBitForm bits[i.val] frame else 0

def affineWord {wires} (bits : Array BitForm) (frame : Frame wires) : UInt64 :=
  packedFrame (affineFrame bits frame)

noncomputable def affineValue {wires} (bits : Array BitForm) (frame : Frame wires) (i : Nat) : F128 :=
  embedF2 (evalBitForm (bits.getD i {}) frame)

theorem affine_evaluation_sum {wires} (bits : Array BitForm) (frame : Frame wires) :
    evalWord (.affine bits) frame.toField =
      ∑ i : Fin bits.size, basis i.val * affineValue bits frame i.val := by
  rw [affine_port_evaluation]
  change ((bits.toList.zipIdx).map
    (fun (form,bit) => basis bit * embedF2 (evalBitForm form frame))).sum = _
  rw [← List.mapIdx_eq_zipIdx_map (f := fun bit form =>
    basis bit * embedF2 (evalBitForm form frame)), List.mapIdx_eq_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp [affineValue, List.get_eq_getElem, Array.getElem_eq_getD]

theorem affine_port_word {wires} (bits : Array BitForm) (frame : Frame wires)
    (fits : bits.size ≤ 64) :
    evalWord (.affine bits) frame.toField = word_to_F128 (affineWord bits frame) := by
  rw [affine_evaluation_sum, affineWord, packedFrame_projection]
  have expanded : (∑ i : Fin 64, basis i.val * (affineFrame bits frame).toField i) =
      ∑ i : Fin 64, if i.val < bits.size then basis i.val * affineValue bits frame i.val else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases inside : i.val < bits.size
    · simp [affineFrame, Frame.toField, affineValue, inside, embedF2_eq, Array.getElem_eq_getD]
    · simp [affineFrame, Frame.toField, inside]
  rw [expanded, sum_prefix fits (fun i => basis i * affineValue bits frame i)]

theorem affineWord_getLsb {wires} (bits : Array BitForm) (frame : Frame wires)
    (i : Fin 64) (inside : i.val < bits.size) :
    (affineWord bits frame).toBitVec.getLsb i = decide (evalBitForm bits[i.val] frame ≠ 0) := by
  change (packedBits (fun bit => decide (affineFrame bits frame bit ≠ 0))).toBitVec.getLsb i = _
  rw [packedBits_getLsb]
  simp [affineFrame, inside]

/-- A fixed output-bit description gives a fixed machine-word bit even when
all other affine bits depend on an adversarial frame. -/
theorem affineWord_fixed_bit {wires} (bits : Array BitForm) (frame : Frame wires)
    (i : Fin 64) (inside : i.val < bits.size) (value : Bool)
    (shape : bits[i.val] = ⟨value,#[]⟩) :
    (affineWord bits frame).toBitVec.getLsb i = value := by
  rw [affineWord_getLsb bits frame i inside, shape]
  cases value <;> simp [evalBitForm, BitForm.linear, BitForm.affineConstant]

theorem affineWord_padding_bit {wires} (bits : Array BitForm) (frame : Frame wires)
    (i : Fin 64) (outside : bits.size ≤ i.val) :
    (affineWord bits frame).toBitVec.getLsb i = false := by
  change (packedBits (fun bit => decide (affineFrame bits frame bit ≠ 0))).toBitVec.getLsb i = false
  rw [packedBits_getLsb]
  simp [affineFrame,show ¬i.val < bits.size by omega]

theorem affineWord_bound {wires} (bits : Array BitForm) (frame : Frame wires)
    (fits : bits.size ≤ 64) : (affineWord bits frame).toNat < 2^bits.size := by
  apply packedFrame_bound _ fits
  intro i high
  simp [affineFrame,show ¬i.val < bits.size by omega]

end RCSModel.Recursive.Components
