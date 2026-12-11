module

public import RCSModel.Recursive.Components

/-! Port consequences of the actual partition descriptors. All statements
quantify over arbitrary satisfying frames, independently of witness generation. -/

@[expose] public section
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

theorem root_entry (width : 2 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (root.toConcrete bus).toAbstract.relation ports) :
    ports.receive 0 ⟨0, by omega⟩ = 0 ∧ ports.receive 0 ⟨1, by omega⟩ = 0 := by
  refine ⟨received_constant root ports valid ⟨0, by decide⟩ _ 0 ?_,
    received_constant root ports valid ⟨0, by decide⟩ _ 0 ?_⟩ <;>
    simp [root, Array.getD_eq_getD_getElem?, Array.getElem?_append]

theorem root_begin (width : 5 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (root.toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨0, by omega⟩ = cursorTag.toUInt64 ∧
    ports.send 0 ⟨2, by omega⟩ = 0 ∧ ports.send 0 ⟨3, by omega⟩ = 0 ∧
    ports.send 0 ⟨1, by omega⟩ = ports.receive 0 ⟨2, by omega⟩ ∧
    ports.send 1 ⟨1, by omega⟩ = ports.send 0 ⟨4, by omega⟩ := by
  refine ⟨sent_constant root ports valid ⟨0, by decide⟩ _ cursorTag ?_,
    sent_constant root ports valid ⟨0, by decide⟩ _ 0 ?_, sent_constant root ports valid ⟨0, by decide⟩ _ 0 ?_,
    sent_received_same root ports valid ⟨0, by decide⟩ ⟨0, by decide⟩ _ _ ?_,
    sent_sent_same root ports valid ⟨1, by decide⟩ ⟨0, by decide⟩ _ _ ?_⟩ <;>
    simp [root, Array.getD_eq_getD_getElem?, Array.getElem?_append]

theorem root_domain (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (root.toConcrete bus).toAbstract.relation ports) (i : Fin 4) :
    ports.send 0 ⟨5+i.val, by omega⟩ = ports.receive 0 ⟨3+i.val, by omega⟩ := by
  apply sent_received_same root ports valid ⟨0, by decide⟩ ⟨0, by decide⟩ _ _
  have shape : ∀ j : Fin 4,
      (root.sends[0]'(by decide)).getD (5+j.val) (.constant 0) =
      (root.receives[0]'(by decide)).getD (3+j.val) (.constant 0) := by
    intro j
    fin_cases j <;> simp [root, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  exact shape i

/-- The entire carried-claim payload is forwarded to the output receipt. -/
theorem root_output_words (width : 141 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (root.toConcrete bus).toAbstract.relation ports) (i : Fin 138) :
    ports.send 1 ⟨2+i.val, by omega⟩ = ports.receive 0 ⟨3+i.val, by omega⟩ := by
  apply sent_received_same root ports valid ⟨1, by decide⟩ ⟨0, by decide⟩ _ _
  simp [root, Array.getElem?_append, Array.getElem?_ofFn, Nat.add_comm, i.isLt, show i.val+1 < 139 by omega]

/-- Done binds both public cursor coordinates: all rows and all child ordinals
have been consumed. -/
theorem done_closed (width : 5 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 0 1)
    (valid : (done.toConcrete bus).toAbstract.relation ports) :
    ports.receive 0 ⟨0, by omega⟩ = cursorTag.toUInt64 ∧
    ports.receive 0 ⟨1, by omega⟩ = ports.receive 0 ⟨2, by omega⟩ ∧
    ports.receive 0 ⟨3, by omega⟩ = ports.receive 0 ⟨4, by omega⟩ := by
  exact ⟨received_constant done ports valid ⟨0, by decide⟩ _ cursorTag rfl,
    received_same done ports valid ⟨0, by decide⟩ _ _ rfl, received_same done ports valid ⟨0, by decide⟩ _ _ rfl⟩

/-- The singleton branch invokes the actual XMSS verifier on the current ROM
address, rather than supplying a new independent signer row. -/
theorem single_xmss (width : 3 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (single.toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨0, by omega⟩ = 0 ∧ ports.send 0 ⟨1, by omega⟩ = 3 ∧
    ports.send 0 ⟨2, by omega⟩ = ports.receive 0 ⟨2, by omega⟩ := by
  exact ⟨sent_constant single ports valid ⟨0, by decide⟩ _ 0 rfl,
    sent_constant single ports valid ⟨0, by decide⟩ _ 3 rfl,
    sent_received_same single ports valid ⟨0, by decide⟩ ⟨0, by decide⟩ _ _ rfl⟩

theorem single_preserves (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (single.toConcrete bus).toAbstract.relation ports) (i : Fin 9)
    (unchanged : i.val ≠ 2) : ports.send 1 ⟨i.val, by omega⟩ = ports.receive 0 ⟨i.val, by omega⟩ := by
  fin_cases i <;> simp_all only [Fin.val_mk, ne_eq, not_true_eq_false]
  all_goals exact sent_received_same single ports valid ⟨1, by decide⟩ ⟨0, by decide⟩ _ _ rfl

theorem child_subrange (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (child.toConcrete bus).toAbstract.relation ports) :
    ports.send 1 ⟨0, by omega⟩ = childInputTag.toUInt64 ∧
    ports.send 1 ⟨1, by omega⟩ = ports.receive 0 ⟨2, by omega⟩ ∧
    ports.send 1 ⟨2, by omega⟩ = ports.send 0 ⟨2, by omega⟩ ∧
    ports.send 1 ⟨3, by omega⟩ = ports.receive 0 ⟨3, by omega⟩ := by
  exact ⟨sent_constant child ports valid ⟨1, by decide⟩ _ childInputTag rfl,
    sent_received_same child ports valid ⟨1, by decide⟩ ⟨0, by decide⟩ _ _ rfl,
    sent_sent_same child ports valid ⟨1, by decide⟩ ⟨0, by decide⟩ _ _ rfl,
    sent_received_same child ports valid ⟨1, by decide⟩ ⟨0, by decide⟩ _ _ rfl⟩

theorem child_domain (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (child.toConcrete bus).toAbstract.relation ports) (i : Fin 4) :
    ports.send 1 ⟨4+i.val, by omega⟩ = ports.receive 0 ⟨5+i.val, by omega⟩ ∧
    ports.send 0 ⟨5+i.val, by omega⟩ = ports.receive 0 ⟨5+i.val, by omega⟩ := by
  fin_cases i <;> exact ⟨sent_received_same child ports valid ⟨1, by decide⟩ ⟨0, by decide⟩ _ _ rfl,
    sent_received_same child ports valid ⟨0, by decide⟩ ⟨0, by decide⟩ _ _ rfl⟩

theorem child_preserves_total (width : 5 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (child.toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨1, by omega⟩ = ports.receive 0 ⟨1, by omega⟩ ∧
    ports.send 0 ⟨4, by omega⟩ = ports.receive 0 ⟨4, by omega⟩ := by
  exact ⟨sent_received_same child ports valid ⟨0, by decide⟩ ⟨0, by decide⟩ _ _ rfl,
    sent_received_same child ports valid ⟨0, by decide⟩ ⟨0, by decide⟩ _ _ rfl⟩

theorem base_no_children (width : 2 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 0 1)
    (valid : (base.toConcrete bus).toAbstract.relation ports) :
    ports.receive 0 ⟨0, by omega⟩ = outputTag.toUInt64 ∧ ports.receive 0 ⟨1, by omega⟩ = 0 := by
  exact ⟨received_constant base ports valid ⟨0, by decide⟩ _ outputTag rfl,
    received_constant base ports valid ⟨0, by decide⟩ _ 0 rfl⟩

/-- Every carried-claim limb of the no-child case is the literal neutral
opening selected by the deployed recursive program. -/
theorem base_claim_words (width : 140 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 0 1)
    (valid : (base.toConcrete bus).toAbstract.relation ports) (i : Fin 134) :
    ports.receive 0 ⟨6+i.val, by omega⟩ =
      (if i.val+6 ∈ [46,48,106,112,114] then 1 else 0) := by
  by_cases h : i.val+6 ∈ [46,48,106,112,114]
  · simp only [h, ↓reduceIte]
    apply received_constant base ports valid ⟨0, by decide⟩ _ 1
    simp [base, Array.getElem?_append, i.isLt, Nat.add_comm, h]
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · simp only [h, ↓reduceIte]
    apply received_constant base ports valid ⟨0, by decide⟩ _ 0
    simp [base, Array.getElem?_append, i.isLt, Nat.add_comm, h]
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega

end RCSModel.Recursive.Components
