module

public import RCSModel.Recursive.ComponentsSlices
public import RCSModel.Recursive.ComponentsAdditions

/-! Bind the checked carry rows to the actual UInt64 cursor words. -/

@[expose] public section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open RCSModel.XMSS

/-- Every satisfying singleton frame increments its decoded start word by one
as an ordinary natural number, with no 32-bit overflow. -/
theorem single_word_increment (checked : CertifiedAdditions) (frame : Frame (64*9))
    (holds : (single.toConcrete bus).boolean.Holds frame) :
    (sliceWord frame 64 32).toNat+1 = (sliceWord frame 512 32).toNat := by
  apply single_increment checked frame holds
    (sliceWord frame 64 32).toNat (sliceWord frame 512 32).toNat
    (sliceWord_bound frame 64 32 (by decide)) (sliceWord_bound frame 512 32 (by decide))
  · intro i hi
    exact wordBitForm_sliceWord frame 64 32 (by decide) (by decide) i hi
  · intro i _
    exact constantBitForm_eval frame 1 i
  · intro i hi
    exact wordBitForm_sliceWord frame 512 32 (by decide) (by decide) i hi

/-- The actual tagged cursor receipt and its successor enforce an ordinary
32-bit increment; the XMSS call uses precisely this same incoming address. -/
theorem single_cursor_increment (checked : CertifiedAdditions) (width : 3 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (single.toConcrete bus).toAbstract.relation ports) :
    (ports.receive 0 ⟨2, by omega⟩).toNat < 2^32 ∧
    (ports.send 1 ⟨2, by omega⟩).toNat < 2^32 ∧
    (ports.receive 0 ⟨2, by omega⟩).toNat+1 = (ports.send 1 ⟨2, by omega⟩).toNat := by
  obtain ⟨frame, holds, _, sent, received⟩ := valid
  have oldProjection := congrFun received ((0 : Fin 1),⟨2, by omega⟩)
  have newProjection := congrFun sent ((1 : Fin 2),⟨2, by omega⟩)
  change evalWord (bitRange 64 32) frame.toField = _ at oldProjection
  change evalWord (bitRange 512 32) frame.toField = _ at newProjection
  have old := word_to_F128_injective
    ((bitRange_sliceWord frame 64 32 (by decide) (by change 96 ≤ 576; omega)).symm.trans oldProjection)
  have next := word_to_F128_injective
    ((bitRange_sliceWord frame 512 32 (by decide) (by change 544 ≤ 576; omega)).symm.trans newProjection)
  refine ⟨?_,?_,?_⟩
  · rw [← old]
    exact sliceWord_bound frame 64 32 (by decide)
  · rw [← next]
    exact sliceWord_bound frame 512 32 (by decide)
  · rw [← old, ← next]
    exact single_word_increment checked frame holds

theorem slice_add_words {component : R1cs} (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).boolean.Holds frame) (a b s : Nat)
    (aInside : a+32 ≤ 64*component.witnessWords)
    (bInside : b+32 ≤ 64*component.witnessWords)
    (sInside : s+32 ≤ 64*component.witnessWords)
    (slice : AddSlice component 32 (wordBitForm a 32) (wordBitForm b 32) (wordBitForm s 32)) :
    (sliceWord frame a 32).toNat + (sliceWord frame b 32).toNat = (sliceWord frame s 32).toNat := by
  apply addRows_sum (by decide) _ _ _ frame
    (fun i hi => wordBitForm_sliceWord frame a 32 (by decide) aInside i hi)
    (fun i hi => wordBitForm_sliceWord frame b 32 (by decide) bInside i hi)
    (fun i hi => wordBitForm_sliceWord frame s 32 (by decide) sInside i hi)
    (slice.equations frame holds)
    (sliceWord_bound frame a 32 (by decide)) (sliceWord_bound frame b 32 (by decide))
    (sliceWord_bound frame s 32 (by decide))

theorem slice_add_constant {component : R1cs} (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).boolean.Holds frame) (a value s : Nat)
    (aInside : a+32 ≤ 64*component.witnessWords)
    (sInside : s+32 ≤ 64*component.witnessWords) (valueBound : value < 2^32)
    (slice : AddSlice component 32 (wordBitForm a 32) (constantBitForm value) (wordBitForm s 32)) :
    (sliceWord frame a 32).toNat + value = (sliceWord frame s 32).toNat := by
  apply addRows_sum (by decide) _ _ _ frame
    (fun i hi => wordBitForm_sliceWord frame a 32 (by decide) aInside i hi)
    (fun i _ => constantBitForm_eval frame value i)
    (fun i hi => wordBitForm_sliceWord frame s 32 (by decide) sInside i hi)
    (slice.equations frame holds)
    (sliceWord_bound frame a 32 (by decide)) valueBound (sliceWord_bound frame s 32 (by decide))

/-- The actual child frame's six range additions enforce a nonempty proper
span, including the row-outside-the-child condition. -/
theorem child_word_proper (checked : CertifiedAdditions) (frame : Frame (64*15))
    (holds : (child.toConcrete bus).boolean.Holds frame) :
    let start := (sliceWord frame 64 32).toNat
    let finish := (sliceWord frame 512 32).toNat
    let total := (sliceWord frame 0 32).toNat
    start < finish ∧ finish ≤ total ∧ 2 ≤ finish-start ∧ finish-start < total := by
  have two := slice_add_constant (component := child) (bus := bus) frame holds 64 2 768
    (by change 96 ≤ 960; omega) (by change 800 ≤ 960; omega) (by decide) checked.two
  have finish := slice_add_words (component := child) (bus := bus) frame holds 768 576 512
    (by change 800 ≤ 960; omega) (by change 608 ≤ 960; omega) (by change 544 ≤ 960; omega) checked.finish
  have total := slice_add_words (component := child) (bus := bus) frame holds 512 640 0
    (by change 544 ≤ 960; omega) (by change 672 ≤ 960; omega) (by change 32 ≤ 960; omega) checked.total
  have outside := slice_add_words (component := child) (bus := bus) frame holds 64 640 832
    (by change 96 ≤ 960; omega) (by change 672 ≤ 960; omega) (by change 864 ≤ 960; omega) checked.outside
  have other := slice_add_constant (component := child) (bus := bus) frame holds 704 1 832
    (by change 736 ≤ 960; omega) (by change 864 ≤ 960; omega) (by decide) checked.other
  exact child_proper_of_additions two finish total outside other

/-- Bind the proper-subrange conclusion to the real cursor's public words. -/
theorem child_cursor_proper (checked : CertifiedAdditions) (width : 3 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (child.toConcrete bus).toAbstract.relation ports) :
    let start := (ports.receive 0 ⟨2, by omega⟩).toNat
    let finish := (ports.send 0 ⟨2, by omega⟩).toNat
    let total := (ports.receive 0 ⟨1, by omega⟩).toNat
    start < finish ∧ finish ≤ total ∧ 2 ≤ finish-start ∧ finish-start < total := by
  obtain ⟨frame, holds, _, sent, received⟩ := valid
  have startProjection := congrFun received ((0 : Fin 1),⟨2, by omega⟩)
  have endProjection := congrFun sent ((0 : Fin 2),⟨2, by omega⟩)
  have totalProjection := congrFun received ((0 : Fin 1),⟨1, by omega⟩)
  change evalWord (bitRange 64 32) frame.toField = _ at startProjection
  change evalWord (bitRange 512 32) frame.toField = _ at endProjection
  change evalWord (bitRange 0 32) frame.toField = _ at totalProjection
  have start := word_to_F128_injective
    ((bitRange_sliceWord frame 64 32 (by decide) (by change 96 ≤ 960; omega)).symm.trans startProjection)
  have finish := word_to_F128_injective
    ((bitRange_sliceWord frame 512 32 (by decide) (by change 544 ≤ 960; omega)).symm.trans endProjection)
  have total := word_to_F128_injective
    ((bitRange_sliceWord frame 0 32 (by decide) (by change 32 ≤ 960; omega)).symm.trans totalProjection)
  change (ports.receive 0 ⟨2, by omega⟩).toNat < (ports.send 0 ⟨2, by omega⟩).toNat ∧
    (ports.send 0 ⟨2, by omega⟩).toNat ≤ (ports.receive 0 ⟨1, by omega⟩).toNat ∧
    2 ≤ (ports.send 0 ⟨2, by omega⟩).toNat - (ports.receive 0 ⟨2, by omega⟩).toNat ∧
    (ports.send 0 ⟨2, by omega⟩).toNat - (ports.receive 0 ⟨2, by omega⟩).toNat <
      (ports.receive 0 ⟨1, by omega⟩).toNat
  rw [← start, ← finish, ← total]
  exact child_word_proper checked frame holds

/-- The child ordinal also increases exactly once, without wraparound. -/
theorem child_ordinal_increment (checked : CertifiedAdditions) (width : 4 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (child.toConcrete bus).toAbstract.relation ports) :
    (ports.receive 0 ⟨3, by omega⟩).toNat+1 = (ports.send 0 ⟨3, by omega⟩).toNat := by
  obtain ⟨frame, holds, _, sent, received⟩ := valid
  have inputProjection := congrFun received ((0 : Fin 1),⟨3, by omega⟩)
  have outputProjection := congrFun sent ((0 : Fin 2),⟨3, by omega⟩)
  change evalWord (bitRange 128 32) frame.toField = _ at inputProjection
  change evalWord (bitRange 896 32) frame.toField = _ at outputProjection
  have input := word_to_F128_injective
    ((bitRange_sliceWord frame 128 32 (by decide) (by change 160 ≤ 960; omega)).symm.trans inputProjection)
  have output := word_to_F128_injective
    ((bitRange_sliceWord frame 896 32 (by decide) (by change 928 ≤ 960; omega)).symm.trans outputProjection)
  rw [← input, ← output]
  exact slice_add_constant (component := child) (bus := bus) frame holds 128 1 896
    (by change 160 ≤ 960; omega) (by change 928 ≤ 960; omega) (by decide) checked.ordinal

end RCSModel.Recursive.Components
