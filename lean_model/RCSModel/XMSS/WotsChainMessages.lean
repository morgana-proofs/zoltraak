module

public import RCSModel.XMSS.WotsChainViews
public import RCSModel.XMSS.WotsMessages

/-! Chain contexts and IDs bound to actual emitted WOTS calls. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def digitPosition (digits : UInt64) (active : Fin 8) (ordinal : Fin 9) : BitVec 64 :=
  slice digits.toBitVec (2*ordinal.val) 2 ^^^ (if ordinal.val < blockCount active then 0 else 3)

theorem WotsRouting.chain_calls {program : CheckedProgram} {lookups : CertifiedWotsLookups program}
    (certificate : WotsRouting lookups) (width : 7 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) lookups.decoder.source.component.sends.size
      lookups.decoder.source.component.receives.size)
    (valid : (lookups.decoder.source.component.toConcrete bus).toAbstract.relation ports) :
    ∃ active : Fin 8, ∃ digits : UInt64,
      (ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨2,by omega⟩).toNat % 8 = active.val ∧
      digits = ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨6,by omega⟩ &&& digitMaskTable active ∧
      ∀ ordinal : Fin 9,
        (ports.send ⟨ordinal.val,by rw [lookups.sends]; omega⟩ ⟨1,by omega⟩).toBitVec =
          4 ^^^ digitPosition digits active ordinal ∧
        (ports.send ⟨ordinal.val,by rw [lookups.sends]; omega⟩ ⟨4,by omega⟩).toBitVec =
          (ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨5,by omega⟩).toBitVec ^^^
            (ordinalTable ordinal active).toBitVec ^^^ (digitPosition digits active ordinal <<< 39) := by
  obtain ⟨frame,holds,_,sent,received⟩ := frame_port_bindings lookups.decoder.source.component ports valid
  let active := decodedIndex (fun bit : Fin 3 => decide (frame ⟨bit.val,by rw [lookups.decoder.words]; omega⟩ ≠ 0))
  let digits := packedFrame (frameWord frame (⟨9,by rw [lookups.decoder.words]; decide⟩ : Fin _))
  have selectors := lookups.decoder.selectors frame holds
  have oldContext := frame_received_physical ports frame received
    ⟨0,by rw [lookups.receipt]; decide⟩ ⟨5,by omega⟩ ⟨3,by rw [lookups.decoder.words]; decide⟩
    (by simp [lookups.receipt,wotsBlockReceipt])
  have oldLow := frame_received_physical ports frame received
    ⟨0,by rw [lookups.receipt]; decide⟩ ⟨6,by omega⟩ ⟨4,by rw [lookups.decoder.words]; decide⟩
    (by simp [lookups.receipt,wotsBlockReceipt])
  have masks := (lookups.masks.sound frame holds).1
  refine ⟨active,digits,lookups.frame_index (by omega) ports frame received,?_,?_⟩
  · rw [oldLow]
    exact masks
  · intro ordinal
    have target := checkedAffine_sent ports frame sent
      ⟨ordinal.val,by rw [lookups.sends]; omega⟩ ⟨1,by omega⟩ (certificate.chainTarget ordinal)
    have context := checkedAffine_sent ports frame sent
      ⟨ordinal.val,by rw [lookups.sends]; omega⟩ ⟨4,by omega⟩ (certificate.chainContext ordinal)
    have position := chainPosition_view frame (by rw [lookups.decoder.words]; decide) active selectors ordinal
    have wordSlice := frameWord_subslice_view frame ⟨9,by rw [lookups.decoder.words]; decide⟩ (2*ordinal.val) 2 (by omega)
    change (sliceWord frame (576+2*ordinal.val) 2).toBitVec = slice digits.toBitVec (2*ordinal.val) 2 at wordSlice
    rw [wordSlice] at position
    change (affineWord (positionForms ordinal) frame).toBitVec = digitPosition digits active ordinal at position
    constructor
    · rw [target,← position]
      exact chainTarget_view frame ordinal
    · rw [context,oldContext,← position]
      exact wotsChainContext_view frame (by rw [lookups.decoder.words]; decide) active selectors ordinal

end RCSModel.XMSS.Production
