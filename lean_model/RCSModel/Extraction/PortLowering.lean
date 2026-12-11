module

public import RCSModel.Extraction.WordLowering

@[expose] public section
namespace RCSModel.Extraction.PermCS

open RCSModel.R1CSKeccakPermCS LeanVM.Parameters

/-- Membership in the embedded 64-bit word field, rather than an arbitrary
extension-field value admitted by the verifier's matrix representation. -/
def WordValued (value : F128) : Prop :=
  ∃ word : F64, (algebraMap F64 F128) word = value

private theorem wordValued_zero : WordValued 0 := ⟨0, map_zero _⟩

private theorem wordValued_one : WordValued 1 := ⟨1, map_one _⟩

private theorem wordValued_word (word : UInt64) : WordValued (word_to_F128 word) :=
  ⟨word_to_F64 word, rfl⟩

private theorem wordValued_add {a b} (ha : WordValued a) (hb : WordValued b) :
    WordValued (a+b) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact ⟨a+b, map_add _ _ _⟩

private theorem wordValued_mul {a b} (ha : WordValued a) (hb : WordValued b) :
    WordValued (a*b) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact ⟨a*b, map_mul _ _ _⟩

private theorem wordValued_map_sum {α} (items : List α) (f : α → F128)
    (valid : ∀ item, WordValued (f item)) : WordValued (items.map f).sum := by
  induction items with
  | nil => exact wordValued_zero
  | cons item items ih => exact wordValued_add (valid item) ih

private theorem wordValued_sum {α} (s : Finset α) (f : α → F128)
    (valid : ∀ item, WordValued (f item)) : WordValued (∑ item ∈ s, f item) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wordValued_zero
  | @insert item s fresh ih =>
    rw [Finset.sum_insert fresh]
    exact wordValued_add (valid item) ih

theorem WordValued.exists_word {value} (valid : WordValued value) :
    ∃ word : UInt64, word_to_F128 word = value := by
  obtain ⟨base, h⟩ := valid
  exact ⟨base.lane, h⟩

theorem PortWord.linear_wordValued (word : PortWord) (column : Nat) :
    WordValued (word.linear column) := by
  cases word with
  | constant value => exact wordValued_zero
  | witness source =>
    simp only [PortWord.linear]
    split
    · exact wordValued_word _
    · exact wordValued_zero
  | affine bits =>
    apply wordValued_map_sum
    rintro ⟨form, bit⟩
    change WordValued (if form.terms.toList.count column % 2 = 1 then basis bit else 0)
    split
    · exact wordValued_word _
    · exact wordValued_zero

theorem PortWord.constant_wordValued (word : PortWord) :
    WordValued word.affineConstant := by
  cases word with
  | constant value => exact wordValued_word _
  | witness source => exact wordValued_zero
  | affine bits =>
    apply wordValued_map_sum
    rintro ⟨form, bit⟩
    change WordValued (if form.constant then basis bit else 0)
    split
    · exact wordValued_word _
    · exact wordValued_zero

/-- Every bit-frame entry embeds as a member of the base field. -/
theorem Frame.toField_wordValued {n} (frame : Frame n) (column : Fin n) :
    WordValued (frame.toField column) := by
  simp only [Frame.toField]
  split
  · exact wordValued_zero
  · exact wordValued_one

/-- Each row of an extracted send/receive map yields a real 64-bit word on
every bit frame. This applies to complete-word, affine-bit and constant ports,
including zero padding; it does not assume that the frame satisfies R1CS. -/
theorem portMatrix_wordValued (ports : Array (Array PortWord)) (words bus : Nat)
    (frame : Frame (64*words)) (row : Fin ports.size × Fin bus) :
    WordValued ((portMatrix ports words bus).eval frame.toField row) := by
  apply wordValued_add
  · change WordValued (∑ column : Fin (64*words),
      (portMatrix ports words bus).linear row column * frame.toField column)
    apply wordValued_sum
    intro column
    exact wordValued_mul (PortWord.linear_wordValued _ _) (Frame.toField_wordValued frame column)
  · exact PortWord.constant_wordValued _

theorem portMatrix_exists_word (ports : Array (Array PortWord)) (words bus : Nat)
    (frame : Frame (64*words)) (row : Fin ports.size × Fin bus) :
    ∃ word : UInt64,
      word_to_F128 word = (portMatrix ports words bus).eval frame.toField row :=
  (portMatrix_wordValued ports words bus frame row).exists_word

/-- The extracted component can always encode both affine port maps as bus
messages on the same frame. In particular, no additional F64-range hypothesis
is needed when connecting these concrete maps to the raw verifier matrices. -/
theorem R1cs.ports_exist (component : R1cs) (bus : Nat)
    (frame : Frame (64*component.witnessWords)) :
    ∃ sent : Fin component.sends.size → Message bus,
      ∃ received : Fin component.receives.size → Message bus,
        (component.toConcrete bus).L.eval frame.toField =
          (fun row => word_to_F128 (sent row.1 row.2)) ∧
        (component.toConcrete bus).R.eval frame.toField =
          (fun row => word_to_F128 (received row.1 row.2)) := by
  classical
  choose sent hs using portMatrix_exists_word component.sends component.witnessWords bus frame
  choose received hr using portMatrix_exists_word component.receives component.witnessWords bus frame
  exact ⟨(fun slot word => sent (slot, word)), (fun slot word => received (slot, word)),
    funext (fun row => (hs row).symm), funext (fun row => (hr row).symm)⟩

end RCSModel.Extraction.PermCS
