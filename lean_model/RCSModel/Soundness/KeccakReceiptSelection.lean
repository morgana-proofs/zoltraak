module

public import RCSModel.Soundness.KeccakPrefixState

/-! Admissibility bounds the number of exceptional slots by one. The native
search therefore covers every live exceptional frame, even when the same
component value could appear at multiple list indices in an arbitrary key. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakOutput

open RCSModel.Standalone

private theorem uniqueFiltered {α : Type} (p : α → Bool) (xs : List α) (i j : Nat) (a b : α)
    (bound : (xs.filter p).length ≤ 1) (left : xs[i]? = some a) (right : xs[j]? = some b)
    (yes : p a = true) (also : p b = true) : i = j := by
  induction xs generalizing i j with
  | nil => simp at left
  | cons x xs ih =>
    have empty (test : p x = true) : (xs.filter p).length = 0 := by
      simpa [List.filter_cons,test] using bound
    have small : (xs.filter p).length ≤ 1 := by
      cases test : p x with
      | false => simpa [List.filter_cons,test] using bound
      | true => simp [empty test]
    have absent {v : α} {k : Nat} (get : xs[k]? = some v) (ok : p v = true)
        (test : p x = true) : False := by
      have has := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_of_getElem? get,ok⟩)
      rw [empty test] at has
      exact (by omega)
    cases i <;> cases j
    · rfl
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at left
      exact False.elim (absent right also (left ▸ yes))
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at right
      exact False.elim (absent left yes (right ▸ also))
    · exact congrArg Nat.succ (ih _ _ small left right)

def allReceipts (s : Standalone.Layout) (words : Nat → UInt64) : Prop :=
  ∀ id c, s.key.components[id]? = some c → c.keccak = true →
    ∀ fits, trueReceipts (s := s) id fits words

theorem all_of_selected {s : Standalone.Layout} (keyOk : s.key.admissible = true)
    {id : Nat} {c : Component} {n : UInt32} (active : Active s id c n) (words : Nat → UInt64) :
    trueReceipts (s := s) id active.fitsBus words ↔ allReceipts s words := by
  constructor
  · intro receipt j d entry exceptional _
    have once : (s.key.components.filter (·.keccak)).length ≤ 1 := by
      simp only [Key.admissible,Bool.and_eq_true,decide_eq_true_eq] at keyOk
      exact keyOk.1.2
    obtain rfl := uniqueFiltered _ _ id j c d once active.component entry active.keccak exceptional
    exact receipt
  · intro all
    exact all _ _ active.component active.keccak _

theorem all_of_no_selected {s : Standalone.Layout} (words : Nat → UInt64)
    (absent : (s.key.components.zip s.statement.counts).zipIdx.find?
      (fun ((c,n),_) ↦ c.keccak && n != 0) = none) : allReceipts s words := by
  intro id c entry exceptional fits y live
  cases value : s.statement.counts[id]? with
  | none => simp [List.getD_eq_getElem?_getD,value] at live
  | some n =>
    have pos : n ≠ 0 := by intro eq; simp [List.getD_eq_getElem?_getD,value,eq] at live
    have mem : ((c,n),id) ∈ (s.key.components.zip s.statement.counts).zipIdx := by
      apply List.mem_zipIdx_iff_getElem?.mpr
      change (List.zipWith Prod.mk s.key.components s.statement.counts)[id]? = some (c,n)
      rw [List.getElem?_zipWith,entry,value]
    have none := List.find?_eq_none.mp absent _ mem
    exact False.elim (none (by simp [exceptional,pos]))

end RCSModel.Soundness.KeccakOutput
end
