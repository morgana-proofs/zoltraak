module

public import RCSModel.Recursive.ComponentsFlagProvenance
public import RCSModel.XMSS.WordPorts

/-! Finite activation sets are sufficient for native tag separation. The
exceptional activation rho is retained rather than assumed Boolean. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

def SmallFlag (value : F128) : Prop := value = 0 ∨ value = 1 ∨ value = rogueFlag
def BinaryField (value : F128) : Prop := value = 0 ∨ value = 1

def MaskExcludedTag (tag : UInt64) : Prop :=
  tag ≠ 0 ∧ tag ≠ unusedTag.toUInt64 ∧ tag ≠ (unusedTag.toUInt64 ^^^ eventDelta.toUInt64)

instance (tag : UInt64) : Decidable (MaskExcludedTag tag) := by
  unfold MaskExcludedTag
  infer_instance

theorem mask_excludes_tag {on : F128} (allowed : SmallFlag on) {tag : UInt64}
    (different : MaskExcludedTag tag) : unusedField+deltaField*on ≠ word_to_F128 tag := by
  intro equality
  rcases allowed with rfl | rfl | rfl
  · rw [mul_zero,add_zero] at equality
    exact different.2.1 (word_to_F128_injective equality).symm
  · rw [mul_one] at equality
    have encoding : unusedField+deltaField = word_to_F128 (unusedTag.toUInt64 ^^^ eventDelta.toUInt64) :=
      (RCSModel.XMSS.Production.word_xor _ _).symm
    exact different.2.2 (word_to_F128_injective (encoding.symm.trans equality)).symm
  · rw [mask_rogue] at equality
    exact different.1 (word_to_F128_injective equality).symm

theorem binary_add {a b : F128} (ha : BinaryField a) (hb : BinaryField b) : BinaryField (a+b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [BinaryField,CharTwo.add_self_eq_zero]

theorem BinaryField.small {value : F128} (binary : BinaryField value) : SmallFlag value := by
  rcases binary with zero | one
  · exact .inl zero
  · exact .inr (.inl one)

theorem unusedField_ne_rom : unusedField ≠ word_to_F128 2 := by
  intro equal
  have words := word_to_F128_injective equal
  exact (by decide : unusedTag.toUInt64 ≠ 2) words

theorem eventField_ne_rom : unusedField+deltaField ≠ word_to_F128 2 := by
  have encoding : unusedField+deltaField = word_to_F128 (unusedTag.toUInt64 ^^^ eventDelta.toUInt64) := by
    exact (RCSModel.XMSS.Production.word_xor _ _).symm
  intro equal
  have words := word_to_F128_injective (encoding.symm.trans equal)
  exact (by decide : (unusedTag.toUInt64 ^^^ eventDelta.toUInt64) ≠ 2) words

theorem mask_ne_rom {on : F128} (allowed : SmallFlag on) :
    unusedField+deltaField*on ≠ word_to_F128 2 := by
  rcases allowed with rfl | rfl | rfl
  · simpa only [mul_zero,add_zero] using unusedField_ne_rom
  · simpa only [mul_one] using eventField_ne_rom
  · rw [mask_rogue]
    exact fun equal => (by decide : (0 : UInt64) ≠ 2) (word_to_F128_injective equal)

def NativeBinaryFlags {words} (w : Fin words → UInt64) (count : Nat) : Prop :=
  ∀ i : Fin count, BinaryField (readNative 0 w (2+i.val))

def NativeRogueFlags {words} (w : Fin words → UInt64) : Prop :=
  (readNative 0 w 2 = 0 ∨ readNative 0 w 2 = rogueFlag) ∧
    ∀ i : Fin 4, readNative 0 w (3+i.val) = 0

theorem axis_small {words} (w : Fin words → UInt64)
    (flags : NativeBinaryFlags w 5 ∨ NativeRogueFlags w) (slot : Fin 13) :
    SmallFlag (nativeFormValue 0 w (flagForm (axisColumns slot))) := by
  have singleton (column : Nat) : nativeFormValue 0 w (flagForm #[column]) = readNative 0 w column := by
    rw [flagForm_eval]; simp
  have pair : nativeFormValue 0 w (flagForm #[4,5]) = readNative 0 w 4+readNative 0 w 5 := by
    rw [flagForm_eval]; simp
  rcases flags with binary | rogue
  · have b2 := binary ⟨0,by decide⟩
    have b3 := binary ⟨1,by decide⟩
    have b4 := binary ⟨2,by decide⟩
    have b5 := binary ⟨3,by decide⟩
    have b6 := binary ⟨4,by decide⟩
    simp only [Nat.reduceAdd] at b2 b3 b4 b5 b6
    unfold axisColumns
    split
    · rw [singleton]; exact b2.small
    · split
      · rw [singleton]; exact b3.small
      · split
        · rw [pair]; exact (binary_add b4 b5).small
        · split
          · rw [singleton]; exact b5.small
          · rw [singleton]; exact b6.small
  · have z3 := rogue.2 ⟨0,by decide⟩
    have z4 := rogue.2 ⟨1,by decide⟩
    have z5 := rogue.2 ⟨2,by decide⟩
    have z6 := rogue.2 ⟨3,by decide⟩
    simp only [Nat.reduceAdd] at z3 z4 z5 z6
    unfold axisColumns
    split
    · rw [singleton]
      rcases rogue.1 with zero | rho
      · exact .inl zero
      · exact .inr (.inr rho)
    · split
      · rw [singleton,z3]; exact .inl rfl
      · split
        · rw [pair,z4,z5,add_zero]; exact .inl rfl
        · split
          · rw [singleton,z5]; exact .inl rfl
          · rw [singleton,z6]; exact .inl rfl

end RCSModel.Recursive.Components
