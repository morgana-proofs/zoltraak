module

public import RCSModel.XMSS.WotsMessageHeader
public import RCSModel.XMSS.Formatters

/-! The leaf formatter's address is the public leaf index with the leaf
domain tag. In the single-layer scheme bit 32 of the context is zero. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

private theorem leaf_address_frame (frame : Frame (64*25)) (key : LeanXmss.LeafIndex)
    (value : (packedFrame (frameWord frame (5 : Fin 25))).toNat=key.val) :
    (affineWord (Array.ofFn leafAddressForm) frame).toBitVec =
      (addressLane (LeanXmss.hashDomainFields (.leaf key))).toBitVec := by
  let idx := packedFrame (frameWord frame (5 : Fin 25))
  have small : idx.toNat<2^32 := by rw [show idx.toNat=key.val from value]; exact key.isLt
  have reserved : idx.toBitVec[32] = false := Nat.testBit_lt_two_pow small
  have keyBits : BitVec.ofNat 32 key.val = idx.toBitVec.extractLsb' 0 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat,idx,value]
  have bit (i : Nat) (h : i<64) :
      decide (frame ⟨320+i,by omega⟩ ≠ 0) = idx.toBitVec[i] :=
    (frameWord_getElem frame (5 : Fin 25) i h).symm
  have inverted (i : Nat) (h : i<64) : decide (frame ⟨320+i,by omega⟩ = 0) = !idx.toBitVec[i] := by
    rw [← bit i h]
    simp
  have zeroFrame : frame ⟨352,by decide⟩ = 0 := by
    simpa using (bit 32 (by decide)).trans reserved
  simp only [addressLane,LeanXmss.hashDomainFields,LeanXmss.tweakFields,UInt64.toBitVec_ofBitVec,keyBits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [affineWord_getLsbD (Array.ofFn leafAddressForm) frame (by simp) ⟨i,hi⟩]
  interval_cases i <;> simp [leafAddressForm,evalBitForm_single,evalBitForm_constant] <;>
    (repeat' (rw [BitVec.getElem_append]; simp)) <;> first | (symm; apply Eq.symm (inverted _ _)) | exact zeroFrame

theorem formatter_leafAddress (width : 8 ≤ bus) (k : Fin 4)
    (p : AbstractPermCS.Ports (Message bus) (formatter k).sends.size (formatter k).receives.size)
    (valid : ((formatter k).toConcrete bus).toAbstract.relation p) (s : Fin (formatter k).sends.size) (j : Fin bus)
    (shape : (formatter k).sends[s.val].getD j.val (.constant 0) = leafAddressBits)
    (key : LeanXmss.LeafIndex) (value : (p.receive ⟨0,by simp [formatter]⟩ ⟨7,by omega⟩).toNat=key.val) :
    p.send s j = addressLane (LeanXmss.hashDomainFields (.leaf key)) := by
  obtain ⟨f,_,_,sent,received⟩ := frame_port_bindings (formatter k) p valid
  change Frame (64*25) at f
  have output := sent s j
  change evalWord ((formatter k).sends[s.val].getD j.val (.constant 0)) f.toField = _ at output
  rw [shape] at output
  have encoded := word_to_F128_injective
    ((affine_port_word (Array.ofFn leafAddressForm) f (by simp)).symm.trans output)
  have head := received ⟨0,by simp [formatter]⟩ ⟨7,by omega⟩
  have headShape : ((formatter k).receives[0]' (by simp [formatter])).getD 7 (.constant 0) = .witness 5 := by simp [formatter,Array.getD]
  rw [headShape] at head
  change evalWord (.witness 5) f.toField = _ at head
  have idx := word_to_F128_injective ((witness_port_evaluation (words := 25) f (5 : Fin 25)).symm.trans head)
  rw [← encoded]
  exact UInt64.eq_of_toBitVec_eq (leaf_address_frame f key ((congrArg UInt64.toNat idx).trans value))

end RCSModel.XMSS.Production
end
