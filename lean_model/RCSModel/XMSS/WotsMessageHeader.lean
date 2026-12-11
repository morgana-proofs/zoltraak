module

public import RCSModel.XMSS.ShortMessage
public import RCSModel.XMSS.WotsEntry
public import RCSModel.XMSS.BitFormOps
public import RCSModel.XMSS.WordSlices

/-! Decode the WOTS entry's compact address from the same constrained frame as
the leaf index in its caller's receipt. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

private theorem header_frame (frame : Frame 896) :
    (affineWord (Array.ofFn messageHeaderForm) frame).toBitVec =
      (msgHeader ((sliceWord frame 192 32).toBitVec.extractLsb' 0 32)).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [affineWord_getLsbD (Array.ofFn messageHeaderForm) frame (by simp) ⟨i,hi⟩]
  interval_cases i <;> simp (disch := omega) [msgHeader,messageHeaderForm,sliceWord_getElem,
    evalBitForm_single,evalBitForm_constant]

theorem wotsEntry_messageHeader (width : 6 ≤ bus) (p : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (wotsEntry.toConcrete bus).toAbstract.relation p) (key : LeanXmss.LeafIndex)
    (value : (p.receive 0 ⟨5,by omega⟩).toNat = key.val) :
    p.send 0 ⟨4,by omega⟩ = msgHeader (BitVec.ofNat 32 key.val) := by
  obtain ⟨frame,_,_,send,receive⟩ := valid
  change Frame 896 at frame
  have head := congrFun send ((0 : Fin 2),⟨4,by omega⟩)
  have idx := congrFun receive ((0 : Fin 1),⟨5,by omega⟩)
  change evalWord (.affine (Array.ofFn messageHeaderForm)) frame.toField = _ at head
  change evalWord (bitRange 192 32) frame.toField = _ at idx
  have word := word_to_F128_injective ((bitRange_sliceWord frame 192 32 (by decide) (by decide)).symm.trans idx)
  have read := word_to_F128_injective ((affine_port_word (Array.ofFn messageHeaderForm) frame (by simp)).symm.trans head)
  have k : (sliceWord frame 192 32).toBitVec.extractLsb' 0 32 = BitVec.ofNat 32 key.val := by
    apply BitVec.eq_of_toNat_eq
    rw [word]
    simp [BitVec.extractLsb'_toNat,value]
  apply UInt64.eq_of_toBitVec_eq
  rw [← read,header_frame,k]

theorem wotsEntry_stateToken (width : 3 ≤ bus) (p : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (wotsEntry.toConcrete bus).toAbstract.relation p) :
    (p.send 1 ⟨2,by omega⟩).toNat = 32*(p.receive 0 ⟨2,by omega⟩).toNat := by
  obtain ⟨frame,_,_,send,receive⟩ := valid
  change Frame 896 at frame
  have token := congrFun send ((1 : Fin 2),⟨2,by omega⟩)
  have row := congrFun receive ((0 : Fin 1),⟨2,by omega⟩)
  change evalWord (.affine (Array.ofFn initialTokenForm)) frame.toField = _ at token
  change evalWord (bitRange 0 32) frame.toField = _ at row
  have index := word_to_F128_injective ((bitRange_sliceWord frame 0 32 (by decide) (by decide)).symm.trans row)
  have raw := word_to_F128_injective ((affine_port_word (Array.ofFn initialTokenForm) frame (by simp)).symm.trans token)
  have shift : (affineWord (Array.ofFn initialTokenForm) frame).toBitVec = (sliceWord frame 0 32).toBitVec <<< 5 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [affineWord_getLsbD (Array.ofFn initialTokenForm) frame (by simp) ⟨i,hi⟩]
    interval_cases i <;> simp (disch := omega) [initialTokenForm,sliceWord_getElem,evalBitForm_single,evalBitForm_constant]
  have nat := congrArg BitVec.toNat shift
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq] at nat
  have bound := sliceWord_bound frame 0 32 (by decide)
  rw [← raw,← index]
  change ((affineWord (Array.ofFn initialTokenForm) frame).toBitVec).toNat = _
  rw [nat]
  change ((sliceWord frame 0 32).toNat * 32) % 2^64 = 32*(sliceWord frame 0 32).toNat
  omega

end RCSModel.XMSS.Production
end
