module

public import RCSModel.XMSS.ShortHash
public import RCSModel.XMSS.BitFormOps
public import RCSModel.XMSS.WordSlices

/-! The 25 single-block permutation inputs as functions of the nine words on the
component's incoming call. In particular the ordinal and Keccak delimiter are
bits of the packed header. -/
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

abbrev shortFrameWord (frame : Frame (64*34)) (i : Fin 34) := packedFrame (frameWord frame i)

theorem short_address_view (frame : Frame (64*34)) :
    (affineWord shortAddressForms frame).toBitVec = shortAddress (shortFrameWord frame 2).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [affineWord_getLsbD shortAddressForms frame (by simp [shortAddressForms]) ⟨i,h⟩]
  interval_cases i <;> simp (disch := omega) [shortAddressForms, shortAddress, slice, shortFrameWord,
    frameWord_getElem, evalBitForm_single, evalBitForm_constant]

theorem short_ordinal_view (frame : Frame (64*34)) :
    (affineWord shortOrdinalForms frame).toBitVec =
      slice (shortFrameWord frame 2).toBitVec 45 6 ^^^ (shortFrameWord frame 5).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [affineWord_getLsbD shortOrdinalForms frame (by simp [shortOrdinalForms]) ⟨i,h⟩]
  interval_cases i <;> simp (disch := omega) [shortOrdinalForms, slice, shortFrameWord,
    frameWord_getElem, evalBitForm_single, evalBitForm_pair, nonzero_add, zero_add]

def shortInputLane (w : Fin 9 → UInt64) (i : Fin 25) : UInt64 :=
  if h : i.val < 2 then w ⟨i.val,by omega⟩
  else if i.val = 2 then UInt64.ofBitVec (shortAddress (w 2).toBitVec)
  else if i.val = 6 then UInt64.ofBitVec (slice (w 2).toBitVec 45 6) ^^^ w 5
  else if h : 4 ≤ i.val ∧ i.val < 10 then w ⟨i.val-1,by omega⟩
  else if i.val = 10 then UInt64.ofBitVec (slice (w 2).toBitVec 51 1)
  else if i.val = 16 then 2^63 else 0

private theorem evalShortConstant (frame : Frame (64*34)) (n : Nat) :
    evalWord (.constant n) frame.toField = word_to_F128 n.toUInt64 := by
  simp [evalWord,PortWord.linear,PortWord.affineConstant]

set_option maxRecDepth 8192 in
private theorem evalShortLane (frame : Frame (64*34)) (i : Fin 25) :
    evalWord (shortLane i) frame.toField = word_to_F128
      (shortInputLane (fun j ↦ shortFrameWord frame ⟨j.val,by omega⟩) i) := by
  have address := congrArg UInt64.ofBitVec (short_address_view frame)
  have ordinal := congrArg UInt64.ofBitVec (short_ordinal_view frame)
  have pad := frameWord_subslice_view frame (2 : Fin 34) 51 1 (by decide)
  unfold shortLane shortInputLane
  by_cases initial : i.val < 2
  · simpa only [ite_eq_left initial,dite_eq_left initial] using witness_port_evaluation frame (⟨i.val,by omega⟩ : Fin 34)
  simp only [ite_eq_right initial,dite_eq_right initial]
  split
  · exact (Recursive.Components.affine_port_word shortAddressForms frame (by simp [shortAddressForms])).trans (congrArg word_to_F128 address)
  · split
    · exact (Recursive.Components.affine_port_word shortOrdinalForms frame (by simp [shortOrdinalForms])).trans (congrArg word_to_F128 ordinal)
    · by_cases data : 4 ≤ i.val ∧ i.val < 10
      · simp only [ite_eq_left data,dite_eq_left data]
        exact witness_port_evaluation frame ⟨i.val-1,by omega⟩
      simp only [ite_eq_right data,dite_eq_right data]
      by_cases delimiter : i.val = 10
      · simp only [ite_eq_left delimiter]
        exact (bitRange_sliceWord frame 179 1 (by decide) (by decide)).trans
          (congrArg word_to_F128 (congrArg UInt64.ofBitVec pad))
      simp only [ite_eq_right delimiter]
      by_cases last : i.val = 16
      · simp only [ite_eq_left last]
        exact (evalShortConstant frame (2^63)).trans (congrArg word_to_F128 (by decide :
          (2^63 : Nat).toUInt64 = (2^63 : UInt64)))
      · simp only [ite_eq_right last]
        exact (evalShortConstant frame 0).trans (congrArg word_to_F128 (by decide :
          (0 : Nat).toUInt64 = (0 : UInt64)))

/-- Every input lane, including capacity and padding, is forced by the short receipt. -/
theorem spongeShort_inputs (fits : 27 ≤ bus) (ports : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (spongeShort.toConcrete bus).toAbstract.relation ports) (i : Fin 25) :
    ports.send 0 ⟨2+i.val,by omega⟩ = shortInputLane
      (fun j ↦ ports.receive 0 ⟨2+j.val,by omega⟩) i := by
  obtain ⟨frame,sent,received⟩ := boolean_port_bindings spongeShort ports valid
  have getWords : (fun j : Fin 9 ↦ ports.receive 0 ⟨2+j.val,by omega⟩) =
      (fun j : Fin 9 ↦ shortFrameWord frame ⟨j.val,by omega⟩) := by
    funext j
    have get := received (0 : Fin 1) ⟨2+j.val,by omega⟩
    have shape : (spongeShort.receives[0]).getD (2+j.val) (.constant 0) = .witness j.val := by
      simp (disch := omega) [spongeShort,Array.getD,Array.getElem_append,Array.getElem_ofFn, show 2+j.val<13 by omega, show ¬2+j.val≤1 by omega]
    simp only [Fin.val_zero] at get
    rw [shape] at get
    exact word_to_F128_injective (get.symm.trans (witness_port_evaluation frame ⟨j.val,by change j.val<34; omega⟩))
  rw [getWords]
  have get := sent (0 : Fin 1) ⟨2+i.val,by omega⟩
  have shape : (spongeShort.sends[0]).getD (2+i.val) (.constant 0) = shortLane i := by
    simp (disch := omega) [spongeShort,Array.getD,Array.getElem_append,Array.getElem_ofFn, show 2+i.val<52 by omega, show ¬2+i.val≤1 by omega, show i.val<25 by omega]
  simp only [Fin.val_zero] at get
  rw [shape] at get
  exact word_to_F128_injective (get.symm.trans (evalShortLane frame i))

end RCSModel.XMSS.Production
end
