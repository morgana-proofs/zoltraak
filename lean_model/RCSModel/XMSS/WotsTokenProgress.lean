module

public import RCSModel.XMSS.NextToken

/-! Monotone authenticated tokens of actual WOTS-loop and state-bus calls. -/

set_option maxRecDepth 8192
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

/-- Every real block visit increments its token exactly once; formatter and
recursive successor receive precisely the same new token. -/
theorem WotsRouting.token_progress {program : CheckedProgram} {lookups : CertifiedWotsLookups program}
    (certificate : WotsRouting lookups) (width : 4 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) lookups.decoder.source.component.sends.size
      lookups.decoder.source.component.receives.size)
    (valid : (lookups.decoder.source.component.toConcrete bus).toAbstract.relation ports) :
    (ports.send ⟨10,by rw [lookups.sends]; decide⟩ ⟨2,by omega⟩).toNat =
      (ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨2,by omega⟩).toNat+1 ∧
    ports.send ⟨9,by rw [lookups.sends]; decide⟩ ⟨3,by omega⟩ =
      ports.send ⟨10,by rw [lookups.sends]; decide⟩ ⟨2,by omega⟩ := by
  obtain ⟨frame,holds,_,sent,received⟩ := frame_port_bindings lookups.decoder.source.component ports valid
  let input := fun bit : Fin 3 => decide (frame ⟨bit.val,by rw [lookups.decoder.words]; omega⟩ ≠ 0)
  let active := decodedIndex input
  let old := packedFrame (frameWord frame (⟨0,by rw [lookups.decoder.words]; decide⟩ : Fin _))
  have selectors := lookups.decoder.selectors frame holds
  have view := nextToken_view frame (by rw [lookups.decoder.words]; decide) active selectors
  have oldProjection := received ⟨0,by rw [lookups.receipt]; decide⟩ ⟨2,by omega⟩
  simp only [lookups.receipt,wotsBlockReceipt] at oldProjection
  change evalWord (.witness 0) frame.toField = _ at oldProjection
  have oldWord := word_to_F128_injective
    ((witness_port_evaluation (words := lookups.decoder.source.component.witnessWords)
      frame ⟨0,by rw [lookups.decoder.words]; decide⟩).symm.trans oldProjection)
  have nextWord := checkedAffine_sent ports frame sent
    ⟨10,by rw [lookups.sends]; decide⟩ ⟨2,by omega⟩ certificate.nextToken
  have formatterWord := checkedAffine_sent ports frame sent
    ⟨9,by rw [lookups.sends]; decide⟩ ⟨3,by omega⟩ certificate.formatterToken
  constructor
  · have index := decodedIndex_sliceWord frame (by rw [lookups.decoder.words]; decide)
    have lowBits := frameWord_slice frame ⟨0,by rw [lookups.decoder.words]; decide⟩ 3 (by decide)
    change (sliceWord frame 0 3).toNat = old.toNat % 8 at lowBits
    change active.val = (sliceWord frame 0 3).toNat at index
    have indexValue : old.toNat % 8 = active.val := (index.trans lowBits).symm
    obtain ⟨rowBound,rowShape⟩ := Array.getElem_of_getElem? lookups.decoder.reserved
    have reserved := zeroRow_sound lookups.decoder.source.component ⟨0,rowBound⟩
      ⟨3,by rw [lookups.decoder.words]; decide⟩ false rowShape frame holds
    change frame ⟨3,by rw [lookups.decoder.words]; decide⟩ = 0 at reserved
    have bit := frameWord_getLsbD frame ⟨0,by rw [lookups.decoder.words]; decide⟩ 3 (by decide)
    change old.toNat.testBit 3 = decide (frame ⟨3,by rw [lookups.decoder.words]; decide⟩ ≠ 0) at bit
    rw [reserved] at bit
    change old.toNat.testBit 3 = false at bit
    rw [Nat.testBit_eq_decide_div_mod_eq] at bit
    have notHigh := of_decide_eq_false bit
    change ¬old.toNat/8%2=1 at notHigh
    have low : old.toBitVec.toNat % 16 = active.val := by
      change old.toNat % 16 = active.val
      omega
    have increment := advanceBlockToken_increment old.toBitVec active low
    rw [nextWord,← oldWord]
    have values := congrArg BitVec.toNat view
    change (affineWord nextTokenForms frame).toNat = (advanceBlockToken old.toBitVec active).toNat at values
    simpa only [UInt64.toNat_toBitVec] using values.trans increment
  · exact formatterWord.trans nextWord.symm

end RCSModel.XMSS.Production
