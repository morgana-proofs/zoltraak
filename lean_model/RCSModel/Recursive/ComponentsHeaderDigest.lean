module

public import RCSModel.Recursive.ComponentsHeaderAbsorb
public import RCSModel.Recursive.ComponentsHeaderCursors

/-! The exceptional child fixes the permutation result. The header block posts
all 25 result lanes for continuation and only the low four on its final HASH. -/
@[expose] public section
set_option maxRecDepth 4096
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production LeanVM.Semantics

private theorem lastBit_word (frame : Frame (64*108)) :
    sliceWord frame 0 1 = if frame 0 = 0 then 0 else 1 := by
  have test := sliceWord_testBit frame 0 1 (by decide) (by decide) (0 : Fin 1)
  have bound := sliceWord_bound frame 0 1 (by decide)
  have cases : (sliceWord frame 0 1).toNat = 0 ∨ (sliceWord frame 0 1).toNat = 1 := by omega
  apply UInt64.toNat_inj.mp
  rcases cases with h | h <;> by_cases v : frame 0 = 0 <;> simp [h,v] at test ⊢

private theorem mask_output (frame : Frame (64*108))
    (holds : (headerBlock.toConcrete bus).field.Holds frame.toField) (j : Fin 21) :
    evalWord (.witness (87+j.val)) frame.toField =
      if frame 0 = 0 then evalWord (.witness (66+j.val)) frame.toField else 0 := by
  have rule : headerBlock.native[j.val] =
      #[flagPlusOne #[0],wordForm (129+j.val),wordForm (150+j.val)] := by
    simp [headerBlock,flagPlusOne,flagForm]
  have product := native_row_equation headerBlock ⟨j.val,by simpa [headerBlock] using j.isLt⟩
    _ _ _ rule frame holds
  change nativeFormValue 1 _ _ * nativeFormValue 1 _ _ = nativeFormValue 1 _ _ at product
  rw [flagPlusOne_eval,flagForm_eval,wordForm_eval,wordForm_eval] at product
  simp only [show (#[0] : Array Nat).toList = [0] from rfl,List.map_singleton,List.sum_singleton] at product
  let w : Fin 108 → UInt64 := wordsOfFrame frame
  change (readNative 1 w 0 + 1) * readNative 1 w (129+j.val) = readNative 1 w (150+j.val) at product
  dsimp only [w] at product
  rw [readNative_frame_bit frame 1 0 (by decide) (by decide)] at product
  have a := readNative_physical_word (wordsOfFrame frame) 1 (66+j.val) (by omega)
  have b := readNative_physical_word (wordsOfFrame frame) 1 (87+j.val) (by omega)
  rw [show 129+j.val=64*1+(66+j.val)-1 by omega,a,
      show 150+j.val=64*1+(87+j.val)-1 by omega,b] at product
  simp only [witnessWord_nativeRead]
  by_cases zero : frame 0 = 0
  · simpa [Frame.toField,zero] using product.symm
  · simpa [Frame.toField,zero,CharTwo.add_self_eq_zero] using product.symm

private theorem hash_lane_shape (j : Fin 25) :
    headerBlock.sends[1].getD (4+j.val) (.constant 0) =
      .witness (if j.val<4 then 62+j.val else 83+j.val) := by
  simp (disch := omega) [headerBlock,Array.getD,Array.getElem_append,Array.getElem_ofFn,
    show 4+j.val<29 by omega,show ¬4+j.val≤3 by omega]

private theorem keccak_output_shape (j : Fin 25) :
    headerBlock.sends[0].getD (27+j.val) (.constant 0) = .witness (62+j.val) := by
  simp (disch := omega) [headerBlock,Array.getD,Array.getElem_append,Array.getElem_ofFn,
    show 27+j.val<52 by omega,show ¬27+j.val<27 by omega,show ¬27+j.val≤1 by omega,
    show ¬27+j.val-2 < 25 by omega,show 27+j.val-2-25=j.val by omega]

theorem header_block_outputs (width : 52 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) 2 18)
    (valid : (headerBlock.toConcrete bus).toAbstract.relation p) (i : Fin 25) :
    p.send 1 ⟨4+i.val,by omega⟩ =
      if i.val<4 ∨ p.send 1 ⟨2,by omega⟩ = 0 then p.send 0 ⟨27+i.val,by omega⟩ else 0 := by
  obtain ⟨frame,_,holds,sent,_⟩ := frame_port_bindings headerBlock p valid
  change Frame (64*108) at frame
  have localOutput := sent (0 : Fin 2) ⟨27+i.val,by omega⟩
  have forwarded := sent (1 : Fin 2) ⟨4+i.val,by omega⟩
  have finalFlag := sent (1 : Fin 2) ⟨2,by omega⟩
  simp only [Fin.val_zero,Fin.val_one] at localOutput forwarded
  rw [keccak_output_shape] at localOutput
  rw [hash_lane_shape] at forwarded
  change evalWord (.witness (62+i.val)) frame.toField = word_to_F128 (p.send 0 ⟨27+i.val,by omega⟩) at localOutput
  change evalWord (.witness (if i.val<4 then 62+i.val else 83+i.val)) frame.toField =
    word_to_F128 (p.send 1 ⟨4+i.val,by omega⟩) at forwarded
  change evalWord (bitRange 0 1) frame.toField = _ at finalFlag
  rw [bitRange_sliceWord frame 0 1 (by decide) (by decide)] at finalFlag
  have flag := (word_to_F128_injective finalFlag).symm.trans (lastBit_word frame)
  rw [flag]
  by_cases low : i.val<4
  · simp only [low,true_or,ite_true] at forwarded ⊢
    exact word_to_F128_injective (forwarded.symm.trans localOutput)
  · let j : Fin 21 := ⟨i.val-4,by omega⟩
    have raw : 66+j.val=62+i.val := by dsimp [j]; omega
    have masked : 87+j.val=83+i.val := by dsimp [j]; omega
    have eq := mask_output frame holds j
    rw [raw,masked,localOutput] at eq
    rw [ite_eq_right low] at forwarded
    by_cases zero : frame 0 = 0
    · simpa [low,zero] using word_to_F128_injective (forwarded.symm.trans (by simpa [zero] using eq))
    · have none : word_to_F128 (p.send 1 ⟨4+i.val,by omega⟩) = word_to_F128 0 := by
        simpa [zero,show word_to_F128 0 = 0 from rfl] using forwarded.symm.trans eq
      simpa [low,zero] using word_to_F128_injective none

/-- Every output lane is authenticated with the same Keccak state that absorbed
the header words, with the 21 unused digest lanes zeroed at finalization. -/
theorem header_block_digest (fits : 52 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) 2 18)
    (valid : (headerBlock.toConcrete bus).toAbstract.relation p) (child : KeccakCall fits (p.send 0)) :
    ∃ (last : Bool) (state : KeccakState), p.send 1 ⟨2,by omega⟩ = (if last then 1 else 0) ∧
      (∀ i : Fin 25, state[i.val] = appliedLane (fun j ↦ p.receive 0 ⟨4+j.val,by omega⟩)
        (fun j ↦ p.receive (blockWordSlot j) ⟨4,by omega⟩) last i) ∧
      ∀ i : Fin 25, p.send 1 ⟨4+i.val,by omega⟩ =
        if i.val<4 ∨ last=false then (keccakF1600 state)[i.val] else 0 := by
  obtain ⟨last,flag,input⟩ := header_block_inputs fits p valid
  obtain ⟨s,sin,sout⟩ := child.lanes fits _
  refine ⟨last,s,flag,fun i ↦ (sin i).symm.trans (input i),?_⟩
  intro i
  rw [header_block_outputs fits p valid i,flag,sout i]
  cases last <;> simp

end RCSModel.Recursive.Components
