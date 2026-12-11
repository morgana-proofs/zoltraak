module

public import RCSModel.XMSS.ChecksumSeries

/-! The shared checksum theorem instantiated by the production loop certificate. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def CertifiedLoopAdditions.checksumSeries {program : CheckedProgram}
    (certificate : CertifiedLoopAdditions program) : ChecksumSeries certificate.wots.component :=
  ⟨certificate.wotsWords,certificate.checksum⟩

theorem CertifiedLoopAdditions.checksum_words {program : CheckedProgram}
    (certificate : CertifiedLoopAdditions program) (ordinal : Fin 9)
    (frame : Frame (64*certificate.wots.component.witnessWords))
    (holds : (certificate.wots.component.toConcrete bus).boolean.Holds frame) :
    (sliceWord frame (checksumPrevious ordinal) 8).toNat +
      (sliceWord frame (576+2*ordinal.val) 2).toNat =
      (sliceWord frame (1792+8*ordinal.val) 8).toNat :=
  certificate.checksumSeries.word ordinal frame holds

theorem CertifiedLoopAdditions.checksum_block {program : CheckedProgram}
    (certificate : CertifiedLoopAdditions program)
    (frame : Frame (64*certificate.wots.component.witnessWords))
    (holds : (certificate.wots.component.toConcrete bus).boolean.Holds frame) :
    (sliceWord frame 384 8).toNat +
      (∑ i ∈ Finset.range 9, (sliceWord frame (576+2*i) 2).toNat) =
      (sliceWord frame 1856 8).toNat := certificate.checksumSeries.block frame holds

end RCSModel.XMSS.Production
