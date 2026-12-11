module

public import RCSModel.Standalone.Opening
import LeanVM.Facts.Layout

/-! Address bounds used when interpreting the sparse universal matrix as one Boolean cube. -/

@[expose] public section
namespace RCSModel.Soundness.KeyShape

open LeanVM.Protocol.Verifier RCSModel.Standalone

private theorem columnBound {n : Nat} (e : Entry)
    (h : e.column.all (· < 2^n) = true) : e.sourceIndex < 2^(1+n) := by
  rw [Entry.sourceIndex, Nat.pow_add]
  cases hc : e.column with
  | none =>
    change 1 < 2 ^ 1 * 2 ^ n
    have := Nat.two_pow_pos n
    omega
  | some i =>
    simp [hc] at h ⊢
    omega

private theorem ordinary {k : Key} {e : Entry} (ok : k.entryAdmissible e = true) :
    e.row < 2^k.outputBits ∧ e.sourceIndex < 2^(1+k.inputBits) := by
  unfold Key.entryAdmissible at ok
  cases h : k.components[e.component]? <;> simp [h] at ok
  exact ⟨ok.1.1.2, columnBound e ok.1.2⟩

theorem fixed_entry (id : Nat) (e : Entry) (he : e ∈ keccakEntries id) :
    e.row < 52 ∧ e.column.all (· < 8192) = true ∧ e.component = id := by
  unfold keccakEntries at he
  rcases List.mem_append.mp he with tag | table
  · split at tag <;> simp_all
  · rcases List.mem_flatMap.mp table with ⟨⟨row,start⟩, block, entry⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp entry
    simp only [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at block
    rcases block with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp <;> omega

/-- Includes both the ordinary source entries and the implicit 50-word Keccak receipt. -/
theorem admissible_entries (k : Key) (h : k.admissible = true) (e : Entry)
    (he : e ∈ k.allEntries) : e.row < 2^k.outputBits ∧ e.sourceIndex < 2^(1+k.inputBits) := by
  simp only [Key.admissible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases List.mem_append.mp he with ordinaryEntry | receipt
  · exact ordinary (h.2 e ordinaryEntry)
  · obtain ⟨⟨c,i⟩,mem,entry⟩ := List.mem_flatMap.mp receipt
    by_cases hk : c.keccak = true
    · simp [hk] at entry
      have cm := List.mem_zipIdx' mem
      have hc := h.1.1.2 c (cm.2 ▸ List.getElem_mem _)
      simp [Key.componentAdmissible, hk] at hc
      obtain ⟨row,col,_⟩ := fixed_entry i e entry
      have address : (8192 : Nat) ≤ 2^k.inputBits :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ k.inputBits from hc.2.1.1.1.2)
      have words := le_two_pow_log2Ceil k.tupleWords
      have output : 2^(log2Ceil k.tupleWords) ≤ 2^k.outputBits :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show log2Ceil k.tupleWords ≤ k.outputBits by
          have := h.1.1.1.2; omega)
      constructor
      · exact lt_of_lt_of_le row (hc.2.2.trans (words.trans output))
      · apply columnBound
        cases hcol : e.column with
        | none => simp
        | some j => simp [hcol] at col ⊢; omega
    · simp [hk] at entry

/-- The selector tables in the fast evaluator index the same component and tuple
coordinates as the sparse tensor. `log2Ceil` rounds the tuple stride upward. -/
theorem selector_layout_bounds (k : Key) (ok : k.admissible = true) (e : Entry) (he : e ∈ k.allEntries) :
    e.component < k.components.length ∧ (6 ≤ e.channel.val →
      e.row % 2^(log2Ceil k.tupleWords) < k.tupleWords ∧
      e.row / 2^(log2Ceil k.tupleWords) < 2^k.slotBits) := by
  simp only [Key.admissible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  rcases List.mem_append.mp he with ordinaryEntry | receipt
  · have entry := ok.2 e ordinaryEntry
    unfold Key.entryAdmissible at entry
    cases hm : k.components[e.component]? with
    | none => simp [hm] at entry
    | some c =>
      obtain ⟨hi,hc⟩ := List.getElem?_eq_some_iff.mp hm
      refine ⟨hi, fun channel ↦ ?_⟩
      have component := ok.1.1.2 c (hc ▸ List.getElem_mem _)
      simp only [Key.componentAdmissible, Bool.and_eq_true, decide_eq_true_eq] at component
      simp [hm, show ¬e.channel.val < 3 by omega, show ¬e.channel.val < 6 by omega] at entry
      refine ⟨entry.2.1, entry.2.2.trans_le ?_⟩
      split
      · exact component.1.1.1
      · exact component.1.1.2
  · obtain ⟨⟨c,i⟩, mem, entry⟩ := List.mem_flatMap.mp receipt
    by_cases hk : c.keccak = true
    · simp [hk] at entry
      obtain ⟨row,_,id⟩ := fixed_entry i e entry
      obtain ⟨hi,hc⟩ := List.mem_zipIdx' mem
      have component := ok.1.1.2 c (hc ▸ List.getElem_mem _)
      simp [Key.componentAdmissible,hk] at component
      have below : e.row < k.tupleWords := row.trans_le component.2.2
      have stride := below.trans_le (le_two_pow_log2Ceil _)
      refine ⟨id ▸ hi, fun _ ↦ ?_⟩
      rw [Nat.div_eq_of_lt stride, Nat.mod_eq_of_lt stride]
      exact ⟨below, Nat.two_pow_pos _⟩
    · simp [hk] at entry

theorem selector_bounds (k : Key) (ok : k.admissible = true) (e : Entry) (he : e ∈ k.allEntries) :
    e.component < 2^k.componentBits ∧ (6 ≤ e.channel.val →
      e.row % 2^(log2Ceil k.tupleWords) < k.tupleWords ∧
      e.row / 2^(log2Ceil k.tupleWords) < 2^k.slotBits) := by
  obtain ⟨layout,port⟩ := selector_layout_bounds k ok e he
  simp only [Key.admissible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨layout.trans_le ok.1.1.1.1.1.1.1.1.1.1,port⟩

end RCSModel.Soundness.KeyShape
