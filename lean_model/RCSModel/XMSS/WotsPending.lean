module

public import RCSModel.XMSS.WotsEndpointRouting
public import RCSModel.XMSS.AffineWordPorts

/-! The single pending word passed between successive leaf-hash blocks. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

private theorem andAll (word : UInt64) : word &&& 18446744073709551615 = word := by
  apply UInt64.toBitVec_inj.mp
  change word.toBitVec &&& BitVec.allOnes 64 = word.toBitVec
  exact BitVec.and_allOnes

private theorem selected_pending (active : Fin 8) (first plain : UInt64) :
    (first &&& firstMaskTable active) ^^^ (plain &&& plainMaskTable active) =
      if active.val=0 then first else if active.val=2 ∨ active.val=4 ∨ active.val=6 then plain else 0 := by
  fin_cases active <;> simp [firstMaskTable,plainMaskTable,andAll]

/-- The pending half-endpoint is selected from actual chain-return words. -/
theorem WotsRouting.pending_word {program : CheckedProgram} {lookups : CertifiedWotsLookups program}
    (certificate : WotsRouting lookups) (direct : WotsDirectPorts lookups) (width : 10 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) lookups.decoder.source.component.sends.size
      lookups.decoder.source.component.receives.size)
    (valid : (lookups.decoder.source.component.toConcrete bus).toAbstract.relation ports) :
    ∃ active : Fin 8,
      (ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨2,by omega⟩).toNat % 8 = active.val ∧
      ports.send ⟨10,by rw [lookups.sends]; decide⟩ ⟨9,by omega⟩ =
        if active.val=0 then ports.send ⟨6,by rw [lookups.sends]; decide⟩ ⟨8,by omega⟩
        else if active.val=2 ∨ active.val=4 ∨ active.val=6 then
          ports.send ⟨8,by rw [lookups.sends]; decide⟩ ⟨8,by omega⟩ else 0 := by
  obtain ⟨frame,holds,_,sent,received⟩ := frame_port_bindings lookups.decoder.source.component ports valid
  let active := decodedIndex (fun bit : Fin 3 => decide (frame ⟨bit.val,by rw [lookups.decoder.words]; omega⟩ ≠ 0))
  have masks := lookups.masks.sound frame holds
  dsimp only at masks
  have pending := checkedAffine_sent ports frame sent
    ⟨10,by rw [lookups.sends]; decide⟩ ⟨9,by omega⟩ certificate.pending
  have expression : affineWord pendingForms frame =
      packedFrame (frameWord frame ⟨50,by rw [lookups.decoder.words]; decide⟩) ^^^
        packedFrame (frameWord frame ⟨51,by rw [lookups.decoder.words]; decide⟩) := by
    apply word_to_F128_injective
    have affine := affine_port_word pendingForms frame (by simp [pendingForms])
    have xor := xor_word_port_evaluation (words := lookups.decoder.source.component.witnessWords) frame
      (⟨50,by rw [lookups.decoder.words]; decide⟩ : Fin lookups.decoder.source.component.witnessWords)
      ⟨51,by rw [lookups.decoder.words]; decide⟩
    exact affine.symm.trans xor
  have first := frame_sent_physical ports frame sent
    ⟨6,by rw [lookups.sends]; decide⟩ ⟨8,by omega⟩ ⟨43,by rw [lookups.decoder.words]; decide⟩
    (by unfold sendWord; rw [direct.chains (⟨6,by decide⟩ : Fin 9)]; rfl)
  have plain := frame_sent_physical ports frame sent
    ⟨8,by rw [lookups.sends]; decide⟩ ⟨8,by omega⟩ ⟨47,by rw [lookups.decoder.words]; decide⟩
    (by unfold sendWord; rw [direct.chains (⟨8,by decide⟩ : Fin 9)]; rfl)
  refine ⟨active,lookups.frame_index (by omega) ports frame received,?_⟩
  rw [pending,expression,masks.2.1,masks.2.2,selected_pending,first,plain]

end RCSModel.XMSS.Production
