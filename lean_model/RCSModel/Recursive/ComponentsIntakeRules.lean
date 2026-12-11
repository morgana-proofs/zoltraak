module

public import RCSModel.Recursive.ComponentsIntakeDescriptions

/-! Universal rebasing rules for actual child-intake frames. -/

@[expose] public section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

theorem intake_start_links {program : CheckedProgram} (checked : CertifiedIntake program) (width : 8 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) checked.start.component.sends.size checked.start.component.receives.size)
    (valid : (checked.start.component.toConcrete bus).toAbstract.relation ports) :
    ports.send checked.first.slot ⟨1,by omega⟩ = ports.receive checked.input.slot ⟨3,by omega⟩ ∧
    ports.send checked.first.slot ⟨2,by omega⟩ = 0 ∧
    ports.send checked.first.slot ⟨3,by omega⟩ = ports.receive checked.input.slot ⟨1,by omega⟩ ∧
    ports.receive checked.last.slot ⟨1,by omega⟩ = ports.receive checked.input.slot ⟨3,by omega⟩ ∧
    ports.receive checked.last.slot ⟨2,by omega⟩ = ports.send checked.publicData.slot ⟨2,by omega⟩ ∧
    ports.receive checked.last.slot ⟨3,by omega⟩ = ports.receive checked.input.slot ⟨2,by omega⟩ ∧
    ports.send checked.publicData.slot ⟨1,by omega⟩ = ports.receive checked.input.slot ⟨3,by omega⟩ ∧
    ∀ i : Fin 4, ports.send checked.publicData.slot ⟨3+i.val,by omega⟩ =
      ports.receive checked.input.slot ⟨4+i.val,by omega⟩ := by
  obtain ⟨frame,_,_,sent,received⟩ := valid
  have first := checked.first.sent_projection (component := checked.start.component) ports frame sent
  have input := checked.input.received_projection (component := checked.start.component) ports frame received
  have last := checked.last.received_projection (component := checked.start.component) ports frame received
  have output (i : Fin 7) : evalWord (intakePublicPrefix.getD i.val (.constant 0)) frame.toField =
      word_to_F128 (ports.send checked.publicData.slot ⟨i.val,by omega⟩) := by
    have value := checked.publicData.sent_projection (component := checked.start.component) ports frame sent ⟨i.val,by omega⟩
    exact (congrArg (fun source => evalWord source frame.toField) (intakeStartPublic_prefix i)).symm.trans value
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact word_to_F128_injective ((first ⟨1,by omega⟩).symm.trans (input ⟨3,by omega⟩))
  · apply word_to_F128_injective
    have projected := (first ⟨2,by omega⟩).symm
    change word_to_F128 (ports.send checked.first.slot ⟨2,by omega⟩) =
      evalWord (.constant 0) frame.toField at projected
    simpa only [evalWord,PortWord.linear,PortWord.affineConstant,zero_mul,Finset.sum_const_zero,
      zero_add,show (0 : Nat).toUInt64 = (0 : UInt64) from rfl] using projected
  · exact word_to_F128_injective ((first ⟨3,by omega⟩).symm.trans (input ⟨1,by omega⟩))
  · exact word_to_F128_injective ((last ⟨1,by omega⟩).symm.trans (input ⟨3,by omega⟩))
  · exact word_to_F128_injective ((last ⟨2,by omega⟩).symm.trans (output ⟨2,by omega⟩))
  · exact word_to_F128_injective ((last ⟨3,by omega⟩).symm.trans (input ⟨2,by omega⟩))
  · exact word_to_F128_injective ((output ⟨1,by omega⟩).symm.trans (input ⟨3,by omega⟩))
  · intro i
    have same : intakePublicPrefix.getD (3+i.val) (.constant 0) =
        intakeStartInput.getD (4+i.val) (.constant 0) := by fin_cases i <;> rfl
    exact word_to_F128_injective ((output ⟨3+i.val,by omega⟩).symm.trans
      ((congrArg (fun source => evalWord source frame.toField) same).trans (input ⟨4+i.val,by omega⟩)))

theorem intake_start_length {program : CheckedProgram} (checked : CertifiedIntake program) (width : 3 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) checked.start.component.sends.size checked.start.component.receives.size)
    (valid : (checked.start.component.toConcrete bus).toAbstract.relation ports) :
    (ports.receive checked.input.slot ⟨1,by omega⟩).toNat +
      (ports.send checked.publicData.slot ⟨2,by omega⟩).toNat =
        (ports.receive checked.input.slot ⟨2,by omega⟩).toNat := by
  obtain ⟨frame,holds,_,sent,received⟩ := valid
  have words := checked.words
  have first := slice32_projection frame 0 (by change 32 ≤ 64*checked.start.component.witnessWords; omega) _
    (checked.input.received_projection (component := checked.start.component) ports frame received ⟨1,by omega⟩)
  have finish := slice32_projection frame 64 (by change 96 ≤ 64*checked.start.component.witnessWords; omega) _
    (checked.input.received_projection (component := checked.start.component) ports frame received ⟨2,by omega⟩)
  have countProjection := checked.publicData.sent_projection (component := checked.start.component) ports frame sent ⟨2,by omega⟩
  have normalized := (congrArg (fun source => evalWord source frame.toField)
    (intakeStartPublic_prefix ⟨2,by decide⟩)).symm.trans countProjection
  have count := slice32_projection frame 448 (by change 480 ≤ 64*checked.start.component.witnessWords; omega) _ normalized
  rw [first,finish,count]
  exact slice_add_words (component := checked.start.component) (bus := bus) frame holds 0 448 64
    (by omega) (by omega) (by omega) checked.length

theorem intake_row_progress {program : CheckedProgram} (checked : CertifiedIntake program) (width : 4 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 2)
    (valid : (intakeRow.toConcrete bus).toAbstract.relation ports) :
    (ports.receive 0 ⟨2,by omega⟩).toNat+1 = (ports.send 1 ⟨2,by omega⟩).toNat ∧
      (ports.receive 0 ⟨3,by omega⟩).toNat+1 = (ports.send 1 ⟨3,by omega⟩).toNat := by
  obtain ⟨frame,holds,_,sent,received⟩ := valid
  have i0 := slice32_projection frame 64 (by change 96 ≤ 832; omega) _
    (congrFun received ((0 : Fin 2),⟨2,by omega⟩))
  have i1 := slice32_projection frame 704 (by change 736 ≤ 832; omega) _
    (congrFun sent ((1 : Fin 2),⟨2,by omega⟩))
  have a0 := slice32_projection frame 128 (by change 160 ≤ 832; omega) _
    (congrFun received ((0 : Fin 2),⟨3,by omega⟩))
  have a1 := slice32_projection frame 768 (by change 800 ≤ 832; omega) _
    (congrFun sent ((1 : Fin 2),⟨3,by omega⟩))
  rw [i0,i1,a0,a1]
  constructor
  · exact slice_add_constant (component := intakeRow) (bus := bus) frame holds 64 1 704
      (by decide) (by decide) (by decide) checked.index
  · exact slice_add_constant (component := intakeRow) (bus := bus) frame holds 128 1 768
      (by decide) (by decide) (by decide) checked.address

theorem intake_row_rebase (width : 11 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 2)
    (valid : (intakeRow.toConcrete bus).toAbstract.relation ports) :
    ports.receive 1 ⟨0,by omega⟩ = 2 ∧
    ports.send 0 ⟨0,by omega⟩ = publicRowTag.toUInt64 ∧
    ports.send 1 ⟨0,by omega⟩ = rowsTag.toUInt64 ∧
    ports.send 0 ⟨1,by omega⟩ = ports.receive 0 ⟨1,by omega⟩ ∧
    ports.send 1 ⟨1,by omega⟩ = ports.receive 0 ⟨1,by omega⟩ ∧
    ports.send 0 ⟨2,by omega⟩ = ports.receive 0 ⟨2,by omega⟩ ∧
    ports.receive 1 ⟨1,by omega⟩ = ports.receive 0 ⟨3,by omega⟩ ∧
    ∀ i : Fin 8, ports.send 0 ⟨3+i.val,by omega⟩ = ports.receive 1 ⟨2+i.val,by omega⟩ := by
  refine ⟨received_constant intakeRow ports valid (1 : Fin 2) _ 2 rfl,
    sent_constant intakeRow ports valid (0 : Fin 2) _ publicRowTag rfl,
    sent_constant intakeRow ports valid (1 : Fin 2) _ rowsTag rfl,
    sent_received_same intakeRow ports valid (0 : Fin 2) (0 : Fin 2) _ _ rfl,
    sent_received_same intakeRow ports valid (1 : Fin 2) (0 : Fin 2) _ _ rfl,
    sent_received_same intakeRow ports valid (0 : Fin 2) (0 : Fin 2) _ _ rfl,?_,?_⟩
  · obtain ⟨frame,_,received⟩ := port_bindings intakeRow ports valid
    apply word_to_F128_injective
    exact (received (1 : Fin 2) ⟨1,by omega⟩).trans (received (0 : Fin 2) ⟨3,by omega⟩).symm
  · intro i
    apply sent_received_same intakeRow ports valid (0 : Fin 2) (1 : Fin 2)
    simp [intakeRow,Array.getElem?_append,Array.getElem?_ofFn,Nat.add_comm,i.isLt]

end RCSModel.Recursive.Components
