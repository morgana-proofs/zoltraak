module

public import RCSModel.XMSS.WotsMessages

/-! The checksum transition bound to actual WOTS-call message words. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

/-- Every block adds precisely its nine masked base-four digits, with no modular
wraparound, to the authenticated input checksum. Disabled digits are zero. -/
theorem WotsDirectPorts.checksum {program : CheckedProgram} {lookups : CertifiedWotsLookups program}
    (certificate : WotsDirectPorts lookups) (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) lookups.decoder.source.component.sends.size
      lookups.decoder.source.component.receives.size)
    (valid : (lookups.decoder.source.component.toConcrete bus).toAbstract.relation ports) :
    ∃ active : Fin 8, ∃ digits : UInt64,
      (ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨2,by omega⟩).toNat % 8 = active.val ∧
      digits = ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨6,by omega⟩ &&& digitMaskTable active ∧
      (ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨8,by omega⟩).toNat +
        (∑ i ∈ Finset.range 9, digits.toNat / 2^(2*i) % 4) =
          (ports.send ⟨10,by rw [lookups.sends]; decide⟩ ⟨8,by omega⟩).toNat := by
  obtain ⟨frame,holds,_,sent,received⟩ := frame_port_bindings lookups.decoder.source.component ports valid
  let active := decodedIndex (fun bit : Fin 3 => decide (frame ⟨bit.val,by rw [lookups.decoder.words]; omega⟩ ≠ 0))
  let digits := packedFrame (frameWord frame (⟨9,by rw [lookups.decoder.words]; decide⟩ : Fin _))
  have oldLow := frame_received_physical ports frame received
    ⟨0,by rw [lookups.receipt]; decide⟩ ⟨6,by omega⟩ ⟨4,by rw [lookups.decoder.words]; decide⟩
    (by simp [lookups.receipt,wotsBlockReceipt])
  have oldSum := frame_received_slice ports frame received
    ⟨0,by rw [lookups.receipt]; decide⟩ ⟨8,by omega⟩ 384 8 (by decide)
    (by rw [lookups.decoder.words]; decide) (by simp [lookups.receipt,wotsBlockReceipt])
  have nextSum := frame_sent_slice ports frame sent
    ⟨10,by rw [lookups.sends]; decide⟩ ⟨8,by omega⟩ 1856 8 (by decide)
    (by rw [lookups.decoder.words]; decide) (by unfold sendWord; rw [certificate.successor]; rfl)
  have masks := (lookups.masks.sound frame holds).1
  change digits = packedFrame (frameWord frame ⟨4,by rw [lookups.decoder.words]; decide⟩) &&& digitMaskTable active at masks
  refine ⟨active,digits,lookups.frame_index (by omega) ports frame received,?_,?_⟩
  · rw [oldLow]
    exact masks
  · have series := lookups.checksums.block frame holds
    have pieces : (∑ i ∈ Finset.range 9,(sliceWord frame (576+2*i) 2).toNat) =
        ∑ i ∈ Finset.range 9,digits.toNat / 2^(2*i) % 4 := by
      apply Finset.sum_congr rfl
      intro i inside
      have bound : i < 9 := Finset.mem_range.mp inside
      exact frameWord_subslice frame ⟨9,by rw [lookups.decoder.words]; decide⟩ (2*i) 2 (by omega)
    rw [pieces] at series
    rw [oldSum,nextSum]
    exact series

end RCSModel.XMSS.Production
