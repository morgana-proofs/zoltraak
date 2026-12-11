module

public import RCSModel.XMSS.PathViews

/-! Ordinary progress of the actual Merkle path controller's authenticated context words. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

private theorem pathLevel_sum {program : CheckedProgram} (certificate : CertifiedPathStep program)
    (frame : Frame 960) (holds : ((pathStep certificate.rows).toConcrete bus).boolean.Holds frame) :
    (sliceWord frame 161 5).toNat+1 = (sliceWord frame 576 32).toNat := by
  have oldBound := sliceWord_bound frame 161 5 (by decide)
  apply addRows_sum (by decide) _ _ _ frame _ _ _ (certificate.level.equations frame holds)
    (by omega) (by decide) (sliceWord_bound frame 576 32 (by decide))
  · intro i hi
    by_cases low : i < 5
    · exact wordBitForm_sliceWord frame 161 5 (by decide) (by decide) i low
    · have high := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le oldBound (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
      simp [wordBitForm,low,evalBitForm_zero,high,bitField]
  · intro i _
    exact constantBitForm_eval frame 1 i
  · intro i hi
    exact wordBitForm_sliceWord frame 576 32 (by decide) (by decide) i hi

private theorem pathProgress_frame {program : CheckedProgram} (certificate : CertifiedPathStep program)
    (frame : Frame 960) (holds : ((pathStep certificate.rows).toConcrete bus).boolean.Holds frame) :
    let current := sliceWord frame 128 38
    let next := affineWord (Array.ofFn pathContextForms) frame
    current.toNat / 2^33 + 1 = next.toNat / 2^33 ∧
      next.toNat % 2^32 = current.toNat / 2 % 2^31 := by
  let current := sliceWord frame 128 38
  let next := affineWord (Array.ofFn pathContextForms) frame
  change current.toNat / 2^33 + 1 = next.toNat / 2^33 ∧
    next.toNat % 2^32 = current.toNat / 2 % 2^31
  have curBound : current.toNat < 2^38 := sliceWord_bound frame 128 38 (by decide)
  have nextBound : next.toNat < 2^39 := by
    simpa only [next,Array.size_ofFn] using affineWord_bound (Array.ofFn pathContextForms) frame (by simp)
  have curQuot : current.toNat/2^33 < 2^5 := by omega
  have nextQuot : next.toNat/2^33 < 2^6 := by omega
  have oldLevel := sliceWord_subrange frame 128 38 33 5 (by decide) (by decide) (by decide)
  have sum := pathLevel_sum certificate frame holds
  have newBound : (sliceWord frame 576 32).toNat < 2^6 := by
    have oldBound := sliceWord_bound frame 161 5 (by decide)
    omega
  have newLevel := sliceWord_subrange frame 576 32 0 6 (by decide) (by decide) (by decide)
  simp only [Nat.add_zero,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt newBound] at newLevel
  have levelView := congrArg (fun value : BitVec 64 => (slice value 33 6).toNat) (path_context_view frame)
  rw [advancePathContext_level] at levelView
  rw [slice_toNat _ 33 6 (by decide),slice_toNat _ 0 6 (by decide)] at levelView
  have lowBound := sliceWord_bound frame 576 6 (by decide)
  change next.toNat/2^33%2^6 = (sliceWord frame 576 6).toNat/2^0%2^6 at levelView
  simp only [Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt nextQuot,Nat.mod_eq_of_lt lowBound] at levelView
  change (sliceWord frame 161 5).toNat = current.toNat/2^33%2^5 at oldLevel
  rw [Nat.mod_eq_of_lt curQuot] at oldLevel
  constructor
  · dsimp only [current,next] at *
    omega
  · have indexView := congrArg (fun value : BitVec 64 => (slice value 0 32).toNat) (path_context_view frame)
    rw [advancePathContext_index] at indexView
    rw [slice_toNat _ 0 32 (by decide),slice_toNat _ 1 31 (by decide)] at indexView
    simpa only [current,next,UInt64.toNat_toBitVec,Nat.pow_zero,Nat.pow_one,Nat.div_one] using indexView

/-- Actual call messages advance one level and shift the authenticated tree index. -/
theorem pathStep_context_progress {program : CheckedProgram} (certificate : CertifiedPathStep program)
    (width : 5 ≤ bus) (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((pathStep certificate.rows).toConcrete bus).toAbstract.relation ports) :
    (ports.receive 0 ⟨4,by omega⟩).toNat / 2^33 + 1 = (ports.send 1 ⟨4,by omega⟩).toNat / 2^33 ∧
    (ports.send 1 ⟨4,by omega⟩).toNat % 2^32 = (ports.receive 0 ⟨4,by omega⟩).toNat / 2 % 2^31 := by
  obtain ⟨frame,holds,_,sent,received⟩ := valid
  change Frame 960 at frame
  have oldProjection := congrFun received ((0 : Fin 1),⟨4,by omega⟩)
  have newProjection := congrFun sent ((1 : Fin 2),⟨4,by omega⟩)
  change evalWord (bitRange 128 38) frame.toField = _ at oldProjection
  change evalWord (.affine (Array.ofFn pathContextForms)) frame.toField = _ at newProjection
  have old := word_to_F128_injective
    ((bitRange_sliceWord frame 128 38 (by decide) (by decide)).symm.trans oldProjection)
  have next := word_to_F128_injective
    ((affine_port_word (Array.ofFn pathContextForms) frame (by simp)).symm.trans newProjection)
  rw [← old,← next]
  exact pathProgress_frame certificate frame holds

/-- Both compact affine words are decoded from the actual authenticated ports.
The existential is the range-checked next level, not auxiliary witness advice. -/
theorem pathStep_header_context {program : CheckedProgram} (certificate : CertifiedPathStep program)
    (width : 5 ≤ bus) (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((pathStep certificate.rows).toConcrete bus).toAbstract.relation ports) :
    ∃ level : UInt64, 1 ≤ level.toNat ∧ level.toNat ≤ 32 ∧
      (ports.send 1 ⟨4,by omega⟩).toBitVec =
        advancePathContext (ports.receive 0 ⟨4,by omega⟩).toBitVec level.toBitVec ∧
      (ports.send 0 ⟨4,by omega⟩).toBitVec =
        pathHashHeader (ports.receive 0 ⟨4,by omega⟩).toBitVec level.toBitVec := by
  obtain ⟨frame,holds,_,sent,received⟩ := valid
  change Frame 960 at frame
  have sum := pathLevel_sum certificate frame holds
  have oldBound := sliceWord_bound frame 161 5 (by decide)
  have newBound : (sliceWord frame 576 32).toNat < 2^6 := by omega
  have small := sliceWord_subrange frame 576 32 0 6 (by decide) (by decide) (by decide)
  simp only [Nat.add_zero,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt newBound] at small
  have oldProjection := congrFun received ((0 : Fin 1),⟨4,by omega⟩)
  have contextProjection := congrFun sent ((1 : Fin 2),⟨4,by omega⟩)
  have headerProjection := congrFun sent ((0 : Fin 2),⟨4,by omega⟩)
  change evalWord (bitRange 128 38) frame.toField = _ at oldProjection
  change evalWord (.affine (Array.ofFn pathContextForms)) frame.toField = _ at contextProjection
  change evalWord (.affine (Array.ofFn pathHeaderForms)) frame.toField = _ at headerProjection
  have old := word_to_F128_injective
    ((bitRange_sliceWord frame 128 38 (by decide) (by decide)).symm.trans oldProjection)
  have context := word_to_F128_injective
    ((affine_port_word (Array.ofFn pathContextForms) frame (by simp)).symm.trans contextProjection)
  have header := word_to_F128_injective
    ((affine_port_word (Array.ofFn pathHeaderForms) frame (by simp)).symm.trans headerProjection)
  refine ⟨sliceWord frame 576 6,by omega,by omega,?_,?_⟩
  · rw [← old,← context]
    exact path_context_view frame
  · rw [← old,← header]
    exact path_header_view frame

end RCSModel.XMSS.Production
