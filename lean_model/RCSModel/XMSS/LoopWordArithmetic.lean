module

public import RCSModel.XMSS.WordPorts
public import RCSModel.XMSS.LoopAdditions

/-! Word-level consequences of the arithmetic rows, without advice hypotheses. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem wordBitForm_eval {words : Nat} (frame : Frame (64*words)) (source : Fin words)
    {width i : Nat} (fits : width ≤ 64) (inside : i < width) :
    evalBitForm (wordBitForm (64*source.val) width i) frame =
      bitField ((packedFrame (frameWord frame source)).toNat.testBit i) := by
  have bitBound : i < 64 := by omega
  have singleton := singleton_eval (⟨64*source.val+i, by omega⟩ : Fin (64*words)) frame false
  change evalBitForm ⟨false, #[64*source.val+i]⟩ frame =
    frame ⟨64*source.val+i, by omega⟩ + 0 at singleton
  simp only [add_zero] at singleton
  have bit := frameWord_bits frame source ⟨i,bitBound⟩
  change bitField ((packedFrame (frameWord frame source)).toNat.testBit i) =
    frame ⟨64*source.val+i, by omega⟩ at bit
  simpa only [wordBitForm, inside, ↓reduceIte, add_zero] using singleton.trans bit.symm

/-- Every actual satisfying batch frame decreases the remaining count by exactly one. -/
theorem CertifiedLoopAdditions.count_words {program : CheckedProgram}
    (certificate : CertifiedLoopAdditions program)
    (frame : Frame (64*certificate.batch.component.witnessWords))
    (holds : (certificate.batch.component.toConcrete bus).boolean.Holds frame) :
    let countSource : Fin certificate.batch.component.witnessWords :=
      ⟨1, by rw [certificate.batchWords]; decide⟩
    let remainingSource : Fin certificate.batch.component.witnessWords :=
      ⟨2, by rw [certificate.batchWords]; decide⟩
    (packedFrame (frameWord frame remainingSource)).toNat + 1 =
      (packedFrame (frameWord frame countSource)).toNat := by
  let countSource : Fin certificate.batch.component.witnessWords :=
    ⟨1, by rw [certificate.batchWords]; decide⟩
  let remainingSource : Fin certificate.batch.component.witnessWords :=
    ⟨2, by rw [certificate.batchWords]; decide⟩
  apply certificate.count_sum frame holds
  · intro i hi
    exact wordBitForm_eval frame remainingSource (by decide) hi
  · intro i hi
    exact wordBitForm_eval frame countSource (by decide) hi
  · apply packedFrame_bound _ (by decide : 32 ≤ 64)
    intro bit high
    change frame ⟨128+bit.val, by rw [certificate.batchWords]; omega⟩ = 0
    let i : Fin 32 := ⟨bit.val-32, by omega⟩
    have row := certificate.remainingRange.zero frame holds i (by rw [certificate.batchWords]; omega)
    convert row using 1
    congr 1
    apply Fin.ext
    dsimp [i]
    omega
  · apply packedFrame_bound _ (by decide : 32 ≤ 64)
    intro bit high
    change frame ⟨64+bit.val, by rw [certificate.batchWords]; omega⟩ = 0
    let i : Fin 32 := ⟨bit.val-32, by omega⟩
    have row := certificate.countRange.zero frame holds i (by rw [certificate.batchWords]; omega)
    convert row using 1
    congr 1
    apply Fin.ext
    dsimp [i]
    omega

end RCSModel.XMSS.Production
