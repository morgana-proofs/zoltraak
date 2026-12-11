module

public import RCSModel.XMSS.Ports

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

noncomputable def evalWord {wires : Nat} (source : PortWord) (frame : Fin wires → F128) : F128 :=
  (∑ column, source.linear column.val * frame column) + source.affineConstant

/-- All port bindings use the same arbitrary satisfying frame. -/
theorem port_bindings (component : R1cs)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports) :
    ∃ frame : Fin (64*component.witnessWords) → F128,
      (∀ slot word, word_to_F128 (ports.send slot word) =
        evalWord ((component.sends[slot.val]).getD word.val (.constant 0)) frame) ∧
      (∀ slot word, word_to_F128 (ports.receive slot word) =
        evalWord ((component.receives[slot.val]).getD word.val (.constant 0)) frame) := by
  obtain ⟨frame, _, _, sent, received⟩ := valid
  refine ⟨frame.toField, ?_, ?_⟩
  · intro slot word
    have equation := congrFun sent (slot,word)
    exact equation.symm
  · intro slot word
    have equation := congrFun received (slot,word)
    exact equation.symm

/-- Source rows and word bindings share the same arbitrary Boolean frame. -/
theorem frame_port_bindings (component : R1cs)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports) :
    ∃ frame : Frame (64*component.witnessWords),
      (component.toConcrete bus).boolean.Holds frame ∧
      (component.toConcrete bus).field.Holds frame.toField ∧
      (∀ slot word, evalWord ((component.sends[slot.val]).getD word.val (.constant 0)) frame.toField =
        word_to_F128 (ports.send slot word)) ∧
      (∀ slot word, evalWord ((component.receives[slot.val]).getD word.val (.constant 0)) frame.toField =
        word_to_F128 (ports.receive slot word)) := by
  obtain ⟨frame,boolean,native,sent,received⟩ := valid
  refine ⟨frame,boolean,native,?_,?_⟩
  · intro slot word
    exact congrFun sent (slot,word)
  · intro slot word
    exact congrFun received (slot,word)

/-- Word-operation arguments can forget rows while retaining a Boolean frame. -/
theorem boolean_port_bindings (component : R1cs)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports) :
    ∃ frame : Frame (64*component.witnessWords),
      (∀ slot word, evalWord ((component.sends[slot.val]).getD word.val (.constant 0)) frame.toField =
        word_to_F128 (ports.send slot word)) ∧
      (∀ slot word, evalWord ((component.receives[slot.val]).getD word.val (.constant 0)) frame.toField =
        word_to_F128 (ports.receive slot word)) := by
  obtain ⟨frame,_,_,sent,received⟩ := frame_port_bindings component ports valid
  exact ⟨frame,sent,received⟩

theorem sent_constant (component : R1cs)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports)
    (slot : Fin component.sends.size) (word : Fin bus) (value : Nat)
    (shape : (component.sends[slot.val]).getD word.val (.constant 0) = .constant value) :
    ports.send slot word = value.toUInt64 := by
  obtain ⟨frame, sent, _⟩ := port_bindings component ports valid
  apply word_to_F128_injective
  rw [sent, shape]
  simp [evalWord, PortWord.linear, PortWord.affineConstant]

theorem sent_received_same (component : R1cs)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports)
    (sendSlot : Fin component.sends.size) (receiveSlot : Fin component.receives.size)
    (sendWord receiveWord : Fin bus)
    (shape : (component.sends[sendSlot.val]).getD sendWord.val (.constant 0) =
      (component.receives[receiveSlot.val]).getD receiveWord.val (.constant 0)) :
    ports.send sendSlot sendWord = ports.receive receiveSlot receiveWord := by
  obtain ⟨frame, sent, received⟩ := port_bindings component ports valid
  apply word_to_F128_injective
  rw [sent, received, shape]

theorem sent_sent_same (component : R1cs)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports)
    (leftSlot rightSlot : Fin component.sends.size) (leftWord rightWord : Fin bus)
    (shape : (component.sends[leftSlot.val]).getD leftWord.val (.constant 0) =
      (component.sends[rightSlot.val]).getD rightWord.val (.constant 0)) :
    ports.send leftSlot leftWord = ports.send rightSlot rightWord := by
  obtain ⟨frame, sent, _⟩ := port_bindings component ports valid
  apply word_to_F128_injective
  rw [sent, sent, shape]

end RCSModel.XMSS.Production
