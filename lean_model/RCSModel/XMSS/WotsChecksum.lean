module

public import RCSModel.XMSS.WotsDigitSum
public import RCSModel.XMSS.WotsBlockRule
public import RCSModel.XMSS.WotsTerminal
public import RCSModel.XMSS.ChainWalk

/-! Bind the running WOTS checksum to actual entry and terminal receipts, and
to the scheme digits consumed by each intermediate block. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

set_option maxHeartbeats 650000 in
theorem terminal_checksum (width : 9 ≤ bus) (p : AbstractPermCS.Ports (Message bus) 0 2)
    (valid : (wotsDone.toConcrete bus).toAbstract.relation p) : (p.receive 0 ⟨8,by omega⟩).toNat=133 := by
  obtain ⟨frame,holds,_,_,rcv⟩ := frame_port_bindings wotsDone p valid
  change Frame 2112 at frame
  have word := frame_received_physical (component := wotsDone) p frame rcv (0 : Fin 2) ⟨8,by omega⟩ (6 : Fin 33)
    (by simp [wotsDone,Array.getD])
  have value : (packedFrame (frameWord frame (6 : Fin 33))).toBitVec = BitVec.ofNat 64 133 := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit inside
    rw [frameWord_getLsbD _ _ _ inside]
    change decide (frame ⟨384+bit,by omega⟩ ≠ 0) = _
    have checked := wotsDone_checksum (bus := bus) frame holds ⟨bit,inside⟩
    change frame ⟨384+bit,by omega⟩ = _ at checked
    rw [checked]
    cases (BitVec.ofNat 64 133).getLsbD bit <;> decide
  rw [word]
  exact congrArg BitVec.toNat value

theorem WotsBlockRule.nextChecksum {source : CheckedProgram} {l : CertifiedWotsLookups source}
    (width : 27 ≤ bus) {p : WotsPorts l bus} {active : Fin 8} {digits : UInt64}
    (rule : WotsBlockRule l width p active digits) (digest : HashSig.Digest)
    (shift : messageDigestAt (wotsInput l p) 6 (by omega) = digest >>> (2*blockStart active))
    (start : (wotsInput l p ⟨8,by omega⟩).toNat=checksumPrefix digest (blockStart active)) :
    (wotsNext l p ⟨8,by omega⟩).toNat = checksumPrefix digest (blockStart active+blockCount active) := by
  rw [← rule.checksum,start,rule.maskedDigits]
  exact checksum_block active _ _ digest shift

theorem WotsBlockRule.nextDigest {source : CheckedProgram} {l : CertifiedWotsLookups source}
    (width : 27 ≤ bus) {p : WotsPorts l bus} {active : Fin 8} {digits : UInt64}
    (rule : WotsBlockRule l width p active digits) (digest : HashSig.Digest)
    (shift : messageDigestAt (wotsInput l p) 6 (by omega) = digest >>> (2*blockStart active)) :
    messageDigestAt (wotsNext l p) 6 (by omega) = digest >>> (2*(blockStart active+blockCount active)) := by
  have progress := rule.digestShift
  change messageDigestAt (wotsNext l p) 6 (by omega) =
    messageDigestAt (wotsInput l p) 6 (by omega) >>> (2*blockCount active) at progress
  rw [progress,shift]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_ushiftRight]
  congr 1 <;> omega

end RCSModel.XMSS.Production
end
