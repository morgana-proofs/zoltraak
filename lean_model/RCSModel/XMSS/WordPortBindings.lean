module

public import RCSModel.XMSS.WotsLookups

/-! Direct physical-word bindings in a single arbitrary satisfying source frame. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem frame_received_physical {component : R1cs}
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (frame : Frame (64*component.witnessWords))
    (received : ∀ slot word, evalWord ((component.receives[slot.val]).getD word.val (.constant 0)) frame.toField =
      word_to_F128 (ports.receive slot word))
    (slot : Fin component.receives.size) (word : Fin bus) (source : Fin component.witnessWords)
    (shape : (component.receives[slot.val]).getD word.val (.constant 0) = .witness source.val) :
    ports.receive slot word = packedFrame (frameWord frame source) := by
  have equation := received slot word
  rw [shape,witness_port_evaluation] at equation
  exact word_to_F128_injective equation.symm

theorem frame_sent_physical {component : R1cs}
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (frame : Frame (64*component.witnessWords))
    (sent : ∀ slot word, evalWord ((component.sends[slot.val]).getD word.val (.constant 0)) frame.toField =
      word_to_F128 (ports.send slot word))
    (slot : Fin component.sends.size) (word : Fin bus) (source : Fin component.witnessWords)
    (shape : sendWord component slot.val word.val = .witness source.val) :
    ports.send slot word = packedFrame (frameWord frame source) := by
  have equation := sent slot word
  have descriptor : sendWord component slot.val word.val =
      (component.sends[slot.val]).getD word.val (.constant 0) := by
    simp [sendWord,Array.getD_eq_getD_getElem?,slot.isLt]
  rw [← descriptor,shape,witness_port_evaluation] at equation
  exact word_to_F128_injective equation.symm

theorem frame_received_slice {component : R1cs}
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (frame : Frame (64*component.witnessWords))
    (received : ∀ slot word, evalWord ((component.receives[slot.val]).getD word.val (.constant 0)) frame.toField =
      word_to_F128 (ports.receive slot word))
    (slot : Fin component.receives.size) (word : Fin bus) (start count : Nat)
    (fits : count ≤ 64) (bounded : start+count ≤ 64*component.witnessWords)
    (shape : (component.receives[slot.val]).getD word.val (.constant 0) = bitRange start count) :
    ports.receive slot word = RCSModel.Recursive.Components.sliceWord frame start count := by
  have equation := received slot word
  rw [shape,RCSModel.Recursive.Components.bitRange_sliceWord frame start count fits bounded] at equation
  exact word_to_F128_injective equation.symm

theorem frame_sent_slice {component : R1cs}
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (frame : Frame (64*component.witnessWords))
    (sent : ∀ slot word, evalWord ((component.sends[slot.val]).getD word.val (.constant 0)) frame.toField =
      word_to_F128 (ports.send slot word))
    (slot : Fin component.sends.size) (word : Fin bus) (start count : Nat)
    (fits : count ≤ 64) (bounded : start+count ≤ 64*component.witnessWords)
    (shape : sendWord component slot.val word.val = bitRange start count) :
    ports.send slot word = RCSModel.Recursive.Components.sliceWord frame start count := by
  have equation := sent slot word
  have descriptor : sendWord component slot.val word.val =
      (component.sends[slot.val]).getD word.val (.constant 0) := by
    simp [sendWord,Array.getD_eq_getD_getElem?,slot.isLt]
  rw [← descriptor,shape,RCSModel.Recursive.Components.bitRange_sliceWord frame start count fits bounded] at equation
  exact word_to_F128_injective equation.symm

end RCSModel.XMSS.Production
