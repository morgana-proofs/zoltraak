module

public import RCSModel.XMSS.Production

/-! Concrete receipt consequences of the certified production descriptors. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

/-- The port matrix binds a constant even for an adversarial satisfying frame. -/
theorem received_constant (component : R1cs)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports)
    (slot : Fin component.receives.size) (word : Fin bus) (value : Nat)
    (shape : (component.receives[slot.val]).getD word.val (.constant 0) = .constant value) :
    ports.receive slot word = value.toUInt64 := by
  obtain ⟨frame, _, _, _, receipt⟩ := valid
  apply word_to_F128_injective
  have equation := congrFun receipt (slot, word)
  dsimp only at equation
  rw [← equation]
  change (∑ column : Fin (64*component.witnessWords),
      ((component.receives[slot.val]).getD word.val (.constant 0)).linear column.val *
        frame.toField column) +
    ((component.receives[slot.val]).getD word.val (.constant 0)).affineConstant = _
  rw [shape]
  simp [PortWord.linear, PortWord.affineConstant]

/-- Repeated sources on a receipt enforce equal words, without decoding the frame. -/
theorem received_same (component : R1cs)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports)
    (slot : Fin component.receives.size) (left right : Fin bus)
    (shape : (component.receives[slot.val]).getD left.val (.constant 0) =
      (component.receives[slot.val]).getD right.val (.constant 0)) :
    ports.receive slot left = ports.receive slot right := by
  obtain ⟨frame, _, _, _, receipt⟩ := valid
  apply word_to_F128_injective
  have hleft := congrFun receipt (slot,left)
  have hright := congrFun receipt (slot,right)
  dsimp only at hleft hright
  rw [← hleft, ← hright]
  change (∑ column : Fin (64*component.witnessWords),
      ((component.receives[slot.val]).getD left.val (.constant 0)).linear column.val *
        frame.toField column) +
      ((component.receives[slot.val]).getD left.val (.constant 0)).affineConstant =
    (∑ column : Fin (64*component.witnessWords),
      ((component.receives[slot.val]).getD right.val (.constant 0)).linear column.val *
        frame.toField column) +
      ((component.receives[slot.val]).getD right.val (.constant 0)).affineConstant
  rw [shape]

/-- Batch termination's actual receipt has call tag zero, callee two and count zero. -/
theorem batchDone_receipt (width : 4 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 0 1)
    (valid : (batchDone.toConcrete bus).toAbstract.relation ports) :
    ports.receive 0 ⟨0, by omega⟩ = 0 ∧
    ports.receive 0 ⟨1, by omega⟩ = 2 ∧
    ports.receive 0 ⟨3, by omega⟩ = 0 := by
  refine ⟨received_constant batchDone ports valid ⟨0, by change 0 < 1; decide⟩ ⟨0, by omega⟩ 0 rfl,
    received_constant batchDone ports valid ⟨0, by change 0 < 1; decide⟩ ⟨1, by omega⟩ 2 rfl, ?_⟩
  obtain ⟨frame, _, _, _, receipt⟩ := valid
  apply word_to_F128_injective
  have equation := congrFun receipt ((0 : Fin 1),⟨3, by omega⟩)
  dsimp only at equation
  rw [← equation]
  change (∑ column : Fin 128, (PortWord.affine #[]).linear column.val *
    frame.toField column) + (PortWord.affine #[]).affineConstant = _
  have encodedZero : word_to_F64 0 = 0 := rfl
  simp [PortWord.linear, PortWord.affineConstant, word_to_F128, encodedZero]

/-- Both terminal hash routines return the two input digest words unchanged. -/
theorem chainDone_returns (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 0 1)
    (valid : (chainDone.toConcrete bus).toAbstract.relation ports) :
    ports.receive 0 ⟨5, by omega⟩ = ports.receive 0 ⟨7, by omega⟩ ∧
    ports.receive 0 ⟨6, by omega⟩ = ports.receive 0 ⟨8, by omega⟩ := by
  exact ⟨received_same chainDone ports valid ⟨0, by change 0 < 1; decide⟩ _ _ rfl,
    received_same chainDone ports valid ⟨0, by change 0 < 1; decide⟩ _ _ rfl⟩

theorem pathDone_returns (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 0 1)
    (valid : (pathDone.toConcrete bus).toAbstract.relation ports) :
    ports.receive 0 ⟨5, by omega⟩ = ports.receive 0 ⟨7, by omega⟩ ∧
    ports.receive 0 ⟨6, by omega⟩ = ports.receive 0 ⟨8, by omega⟩ := by
  exact ⟨received_same pathDone ports valid ⟨0, by change 0 < 1; decide⟩ _ _ rfl,
    received_same pathDone ports valid ⟨0, by change 0 < 1; decide⟩ _ _ rfl⟩

end RCSModel.XMSS.Production
