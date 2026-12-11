module

public import RCSModel.Soundness.KeccakReceiptRows
public import RCSModel.Soundness.KeccakSelected

/-! The fixed channel-7 entries evaluate to the padded PermCS message.
The target weight is arbitrary, so it can select one row or contract all
tuple words with the bus fingerprint challenges. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakEndpoints

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.R1CSKeccakPermCS
open RCSModel.Extraction.PermCS.NativeAgreement RCSModel.Soundness.Tiling Finset

private theorem pad_sum {n width : Nat} (fits : n ≤ width) (data : Fin n → UInt64) (weight : Nat → E) :
    (∑ j : Fin width, weight j.val * word_to_F128 (Fin.rightpad width 0 data j)) =
      ∑ j : Fin n, weight j.val * word_to_F128 (data j) := by
  let term := fun i ↦ if h : i < n then weight i * word_to_F128 (data ⟨i,h⟩) else 0
  have full : (∑ j : Fin width, weight j.val * word_to_F128 (Fin.rightpad width 0 data j)) =
      ∑ i ∈ range width,term i := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    by_cases h : i.val < n <;> simp [term,Fin.rightpad,h,show word_to_F128 (0:UInt64) = 0 from rfl]
  rw [full,← Finset.sum_subset (Finset.range_mono fits) (fun i _ hi ↦ by
    simp only [term,dite_eq_right (Finset.mem_range.mpr.mt hi)]),← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ ↦ by simp only [term,dite_eq_left i.isLt]

theorem receiptWeight_eq {bus : Nat} (fits : 52 ≤ bus) (s : Standalone.Layout) (w : Nat → UInt64)
    (id y : Nat) (weight : Nat → E) :
    receiptWeight s w id y weight =
      ∑ j : Fin bus, weight j.val * word_to_F128 (receipt s w id y j) := by
  unfold receipt
  rw [pad_sum fits,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,show word_to_F128 (0:UInt64) = 0 from rfl,mul_zero,zero_add]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [Fin.sum_univ_add (a := 25) (b := 25)]
  simp only [Fin.val_succ,Fin.val_zero,Fin.val_castAdd,Fin.val_natAdd,Fin.append_left,Fin.append_right]
  simp only [receiptWeight,show (0:Nat)+1=1 from rfl]
  simp only [show ∀ k : Nat, k+1+1=2+k by omega, add_assoc]
  simp only [show ∀ k : Nat, 25+(2+k)=27+k by omega]

private theorem keccak_bit_view {s : Standalone.Layout} (keyOk : s.key.admissible = true) {id : Nat}
    {c : Component} (comp : s.key.components[id]? = some c) (exceptional : c.keccak = true) (a : Nat) :
    c.viewAt a = .bit := by
  simp only [Key.admissible,Bool.and_eq_true,List.all_eq_true] at keyOk
  have ok := keyOk.1.1.2 c (List.mem_of_getElem? comp)
  cases b : c.booleanWords with
  | none => simpa [Key.componentAdmissible,exceptional,b,Component.viewAt] using
      (show c.view = .bit from by simp [Key.componentAdmissible,exceptional,b] at ok; grind)
  | some v => simp [Key.componentAdmissible,exceptional,b] at ok

/-- On each indexed instance the actual mixed word/bit read gives the two
25-word states using only the implicit receive rows. -/
theorem receipt_matrix {s : Standalone.Layout} (valid : s.valid = true) (keyOk : s.key.admissible = true)
    (words : Nat → UInt64) {id : Nat} {c : Component} {n : UInt32} (active : KeccakOutput.Active s id c n)
    (y : Nat) (inside : y < 2^s.header.instanceBits.toNat) (weight : Nat → Nat → Nat → E) :
    ((keccakEntries id).map (weighted weight (fun z j ↦
      F64_to_F128 (localWord s words y z j) + bitEmbedding (localBit s words y z j)))).sum =
      ∑ j : Fin s.key.tupleWords, weight id 7 j.val * word_to_F128 (receipt s words id y j) := by
  rw [← receiptWeight_eq active.fitsBus]
  apply implicit_rows
  intro block member i hi
  have hb : block=1 ∨ block=2 := by simpa using member
  have address : 2048*block+i < 2^s.key.inputBits :=
    lt_of_lt_of_le (by rcases hb with rfl|rfl <;> omega : 2048*block+i < 2^13)
      (Nat.pow_le_pow_right (by decide) active.fitsWire)
  have zero : localWord s words y id (2048*block+i) = 0 :=
    readWitness_zero valid keyOk _ _ _ _ _ _ active.component address inside active.fitsId
      (Or.inl (by rw [keccak_bit_view keyOk active.component active.keccak]; decide))
  rw [zero,show F64_to_F128 0=0 from map_zero (algebraMap F64 F128),zero_add]

/-- A single selected raw row. Rows above the padded tuple width and all
other channels have value zero. -/
theorem receipt_row {s : Standalone.Layout} (valid : s.valid = true) (keyOk : s.key.admissible = true)
    (words : Nat → UInt64) {id : Nat} {c : Component} {n : UInt32} (active : KeccakOutput.Active s id c n)
    (y : Nat) (inside : y < 2^s.header.instanceBits.toNat) (ch row : Nat) :
    let weight := fun z k r ↦ if z=id ∧ k=ch ∧ r=row then (1:E) else 0
    ((keccakEntries id).map (weighted weight (fun z j ↦
      F64_to_F128 (localWord s words y z j) + bitEmbedding (localBit s words y z j)))).sum =
      if ch=7 then (if h : row < s.key.tupleWords then word_to_F128 (receipt s words id y ⟨row,h⟩) else 0) else 0 := by
  dsimp only
  rw [receipt_matrix valid keyOk words active y inside]
  by_cases channel : ch=7
  · subst ch
    by_cases fits : row < s.key.tupleWords
    · let i : Fin s.key.tupleWords := ⟨row,fits⟩
      have test (j : Fin s.key.tupleWords) : j.val=row ↔ j=i := ⟨fun eq ↦ Fin.ext eq,fun eq ↦ eq ▸ rfl⟩
      simp [fits,test,i,ite_mul]
    · simp [fits,fun j : Fin s.key.tupleWords ↦ (ne_of_lt (lt_of_lt_of_le j.isLt (Nat.le_of_not_gt fits)))]
  · simp [channel,Ne.symm channel]

end RCSModel.Soundness.KeccakEndpoints
end
