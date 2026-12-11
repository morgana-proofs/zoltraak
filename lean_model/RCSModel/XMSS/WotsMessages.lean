module

public import RCSModel.XMSS.WotsDirectPorts
public import RCSModel.XMSS.WordPortBindings

/-! WOTS local data flow stated in authenticated message words. -/

set_option maxRecDepth 8192
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

/-- The128-bit digest passed to the successor discards exactly the active digits. -/
theorem WotsDirectPorts.digest_shift {program : CheckedProgram} {lookups : CertifiedWotsLookups program}
    (certificate : WotsDirectPorts lookups) (width : 8 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) lookups.decoder.source.component.sends.size
      lookups.decoder.source.component.receives.size)
    (valid : (lookups.decoder.source.component.toConcrete bus).toAbstract.relation ports) :
    ∃ active : Fin 8,
      (ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨2,by omega⟩).toNat % 8 = active.val ∧
      ((ports.send ⟨10,by rw [lookups.sends]; decide⟩ ⟨7,by omega⟩).toBitVec ++
        (ports.send ⟨10,by rw [lookups.sends]; decide⟩ ⟨6,by omega⟩).toBitVec) =
      ((ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨7,by omega⟩).toBitVec ++
        (ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨6,by omega⟩).toBitVec) >>> (2*blockCount active) := by
  obtain ⟨frame,holds,_,sent,received⟩ := frame_port_bindings lookups.decoder.source.component ports valid
  let active := decodedIndex (fun bit : Fin 3 => decide (frame ⟨bit.val,by rw [lookups.decoder.words]; omega⟩ ≠ 0))
  have oldLow := frame_received_physical ports frame received
    ⟨0,by rw [lookups.receipt]; decide⟩ ⟨6,by omega⟩ ⟨4,by rw [lookups.decoder.words]; decide⟩
    (by simp [lookups.receipt,wotsBlockReceipt])
  have oldHigh := frame_received_physical ports frame received
    ⟨0,by rw [lookups.receipt]; decide⟩ ⟨7,by omega⟩ ⟨5,by rw [lookups.decoder.words]; decide⟩
    (by simp [lookups.receipt,wotsBlockReceipt])
  have nextLow := frame_sent_physical ports frame sent
    ⟨10,by rw [lookups.sends]; decide⟩ ⟨6,by omega⟩ ⟨48,by rw [lookups.decoder.words]; decide⟩
    (by unfold sendWord; rw [certificate.successor]; rfl)
  have nextHigh := frame_sent_physical ports frame sent
    ⟨10,by rw [lookups.sends]; decide⟩ ⟨7,by omega⟩ ⟨49,by rw [lookups.decoder.words]; decide⟩
    (by unfold sendWord; rw [certificate.successor]; rfl)
  refine ⟨active,lookups.frame_index (by omega) ports frame received,?_⟩
  have shifted := lookups.shifts.sound frame holds
  change blockBits frame 3072 128 _ = blockBits frame 256 128 _ >>> (2*blockCount active) at shifted
  have input := blockBits_pair frame ⟨4,by rw [lookups.decoder.words]; decide⟩
    ⟨5,by rw [lookups.decoder.words]; decide⟩ rfl
  have output := blockBits_pair frame ⟨48,by rw [lookups.decoder.words]; decide⟩
    ⟨49,by rw [lookups.decoder.words]; decide⟩ rfl
  change blockBits frame 256 128 _ = _ at input
  change blockBits frame 3072 128 _ = _ at output
  rw [input,output] at shifted
  rw [oldLow,oldHigh,nextLow,nextHigh]
  exact shifted

/-- The recursive call's returned leaf is the current call's claimed leaf. -/
theorem WotsDirectPorts.return_link {program : CheckedProgram} {lookups : CertifiedWotsLookups program}
    (certificate : WotsDirectPorts lookups) (width : 12 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) lookups.decoder.source.component.sends.size
      lookups.decoder.source.component.receives.size)
    (valid : (lookups.decoder.source.component.toConcrete bus).toAbstract.relation ports) :
    ports.send ⟨10,by rw [lookups.sends]; decide⟩ ⟨10,by omega⟩ =
      ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨10,by omega⟩ ∧
    ports.send ⟨10,by rw [lookups.sends]; decide⟩ ⟨11,by omega⟩ =
      ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨11,by omega⟩ := by
  obtain ⟨frame,_,_,sent,received⟩ := frame_port_bindings lookups.decoder.source.component ports valid
  constructor
  · have old := frame_received_physical ports frame received
      ⟨0,by rw [lookups.receipt]; decide⟩ ⟨10,by omega⟩ ⟨52,by rw [lookups.decoder.words]; decide⟩
      (by simp [lookups.receipt,wotsBlockReceipt])
    have next := frame_sent_physical ports frame sent
      ⟨10,by rw [lookups.sends]; decide⟩ ⟨10,by omega⟩ ⟨52,by rw [lookups.decoder.words]; decide⟩
      (by unfold sendWord; rw [certificate.successor]; rfl)
    exact next.trans old.symm
  · have old := frame_received_physical ports frame received
      ⟨0,by rw [lookups.receipt]; decide⟩ ⟨11,by omega⟩ ⟨53,by rw [lookups.decoder.words]; decide⟩
      (by simp [lookups.receipt,wotsBlockReceipt])
    have next := frame_sent_physical ports frame sent
      ⟨10,by rw [lookups.sends]; decide⟩ ⟨11,by omega⟩ ⟨53,by rw [lookups.decoder.words]; decide⟩
      (by unfold sendWord; rw [certificate.successor]; rfl)
    exact next.trans old.symm

end RCSModel.XMSS.Production
