module

public import RCSModel.Extraction.ComponentRelation

/-! Construct the actual padded bus messages of a shared physical frame.
All port coefficients lie in the 64-bit subfield, so every port output has
a unique word encoding even when ordinary gates use both extension limbs. -/
@[expose] public section
namespace RCSModel.Soundness.FramePorts

open R1CSKeccakPermCS Extraction.PermCS Extraction.PermCS.NativeAgreement

private abbrev words : Subring F128 := (algebraMap F64 F128).range

private theorem word_mem (v : UInt64) : word_to_F128 v ∈ words := ⟨word_to_F64 v,rfl⟩

private theorem basis_mem (i : Nat) : basis i ∈ words := word_mem _

private theorem mapped {α : Type} (xs : List α) (f : α → F128) (hf : ∀ x, f x ∈ words) :
    (xs.map f).sum ∈ words := by
  apply words.list_sum_mem
  intro x mem
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  exact hf a

private theorem coefficients (p : PortWord) (j : Nat) :
    p.linear j ∈ words ∧ p.affineConstant ∈ words := by
  cases p with
  | constant w => exact ⟨words.zero_mem,word_mem _⟩
  | witness i =>
    refine ⟨?_,words.zero_mem⟩
    change (if j/64=i then basis (j%64) else 0) ∈ words
    split
    · exact basis_mem _
    · exact words.zero_mem
  | affine fs =>
    constructor
    · apply mapped
      rintro ⟨f,b⟩
      dsimp only
      split
      · exact basis_mem _
      · exact words.zero_mem
    · apply mapped
      rintro ⟨f,b⟩
      dsimp only
      split
      · exact basis_mem _
      · exact words.zero_mem

theorem port_encodes (ps : Array (Array PortWord)) (z : Frame (64*n)) (r : Fin ps.size × Fin bus) :
    ∃! w : UInt64, word_to_F128 w = (portMatrix ps n bus).eval z.toField r := by
  let p := ps[r.1].getD r.2.val (.constant 0)
  have h : (portMatrix ps n bus).eval z.toField r ∈ words := by
    change (∑ j : Fin (64*n), p.linear j.val * z.toField j) + p.affineConstant ∈ words
    refine words.add_mem (words.sum_mem fun j _ ↦ words.mul_mem (coefficients p j.val).1 ?_) (coefficients p 0).2
    unfold Frame.toField
    split
    · exact words.zero_mem
    · exact words.one_mem
  obtain ⟨k,hk⟩ := h
  refine ⟨k.lane,hk,?_⟩
  exact fun w eq ↦ word_to_F128_injective (eq.trans hk.symm)

noncomputable def message (ps : Array (Array PortWord)) (z : Frame (64*n))
    (i : Fin ps.size) (b : Fin bus) : UInt64 := (port_encodes ps z (i,b)).exists.choose

theorem message_eq (ps : Array (Array PortWord)) (z : Frame (64*n)) (i : Fin ps.size) (b : Fin bus) :
    word_to_F128 (message ps z i b) = (portMatrix ps n bus).eval z.toField (i,b) :=
  (port_encodes ps z (i,b)).exists.choose_spec

noncomputable def ports {bus : Nat} (c : R1cs) (z : Frame (64*c.witnessWords)) :
    AbstractPermCS.Ports (Message bus) c.sends.size c.receives.size :=
  ⟨message c.sends z,message c.receives z⟩

theorem relation {bus : Nat} (c : R1cs) (z : Frame (64*c.witnessWords))
    (bits : (c.toConcrete bus).boolean.Holds z) (native : (c.toConcrete bus).field.Holds z.toField) :
    (c.toConcrete bus).toAbstract.relation (ports c z) := by
  refine ⟨z,bits,native,?_,?_⟩
  · funext ⟨i,b⟩
    exact (message_eq c.sends z i b).symm
  · funext ⟨i,b⟩
    exact (message_eq c.receives z i b).symm

end RCSModel.Soundness.FramePorts
end
