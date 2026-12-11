module

public import RCSModel.AbstractPermCS
public import Mathlib.Data.Finset.Lattice.Fold

/-!
A call-only projection of a permutation trace. Every visit has one receipt and
zero or more child calls. Matching is with multiplicity; no unique call ID or
injective receipt encoding is assumed. A decreasing rank excludes disconnected
call cycles. Other buses (public ROM, RAM, and state messages) must be projected
away before applying this result.
-/

@[expose] public section

namespace RCSModel.XMSS.CallTrees

/-- A typed local rule may contain existentially quantified private frame data. -/
inductive Derives {Msg : Type*} (Local : Msg → List Msg → Prop) : Msg → Prop
  | step {message children} : Local message children →
      (∀ child ∈ children, Derives Local child) → Derives Local message

variable {Msg Visit : Type*} [Fintype Visit]

/-- The finite call projection; repetitions are represented by distinct visits. -/
structure Trace where
  receipt : Visit → Msg
  children : Visit → List Msg

namespace Trace

noncomputable def receipts (trace : Trace (Msg := Msg) (Visit := Visit)) : Multiset Msg :=
  ∑ visit, {trace.receipt visit}

noncomputable def calls (trace : Trace (Msg := Msg) (Visit := Visit)) : Multiset Msg :=
  ∑ visit, (trace.children visit : Multiset Msg)

/-- The statement sends root calls, while each visit receives its own call. -/
def Balanced (trace : Trace (Msg := Msg) (Visit := Visit)) (roots : Multiset Msg) : Prop :=
  roots + trace.calls = trace.receipts

theorem receipt_exists (trace : Trace (Msg := Msg) (Visit := Visit))
    {message : Msg} (member : message ∈ trace.receipts) :
    ∃ visit, trace.receipt visit = message := by
  classical
  simpa [receipts, Multiset.mem_sum, Multiset.mem_singleton, eq_comm] using member

theorem child_mem_calls (trace : Trace (Msg := Msg) (Visit := Visit))
    (visit : Visit) {child : Msg} (member : child ∈ trace.children visit) :
    child ∈ trace.calls := by
  classical
  simp only [calls, Multiset.mem_sum]
  exact ⟨visit, Finset.mem_univ _, member⟩

/--
Local soundness plus strict call progress converts multiset balance into typed
call derivations. Equal receipts can share a derivation; this is sufficient for
semantic acceptance and does not claim a bijection of the trace with a tree.
-/
theorem derives_roots (trace : Trace (Msg := Msg) (Visit := Visit))
    {Local : Msg → List Msg → Prop} {roots : Multiset Msg}
    (balanced : trace.Balanced roots)
    (localRule : ∀ visit, Local (trace.receipt visit) (trace.children visit))
    (rank : Msg → Nat)
    (decreases : ∀ visit child, child ∈ trace.children visit →
      rank child < rank (trace.receipt visit)) :
    ∀ root ∈ roots, Derives Local root := by
  have all : ∀ height message, rank message = height → message ∈ trace.receipts →
      Derives Local message := by
    intro height
    induction height using Nat.strong_induction_on with
    | ind height ih =>
      intro message eqHeight member
      obtain ⟨visit, receiptEq⟩ := trace.receipt_exists member
      rw [← receiptEq]
      apply Derives.step (localRule visit)
      intro child childMem
      apply ih (rank child)
      · rw [← eqHeight, ← receiptEq]
        exact decreases visit child childMem
      · rfl
      · rw [← balanced]
        exact Multiset.mem_add.mpr (Or.inr (trace.child_mem_calls visit childMem))
  intro root rootMem
  apply all (rank root) root rfl
  rw [← balanced]
  exact Multiset.mem_add.mpr (Or.inl rootMem)

/-- Reachability follows actual visit labels, allowing repeated receipts. -/
inductive Reachable (trace : Trace (Msg := Msg) (Visit := Visit)) (roots : Multiset Msg) : Visit → Prop
  | root {visit} : trace.receipt visit ∈ roots → Reachable trace roots visit
  | child {parent visit} : Reachable trace roots parent →
      trace.receipt visit ∈ trace.children parent → Reachable trace roots visit

/-- No disconnected visits remain when every call strictly decreases a bounded rank. -/
theorem reachable (trace : Trace (Msg := Msg) (Visit := Visit)) {roots : Multiset Msg}
    (balanced : trace.Balanced roots) (rank : Msg → Nat)
    (decreases : ∀ visit child, child ∈ trace.children visit →
      rank child < rank (trace.receipt visit)) : ∀ visit, trace.Reachable roots visit := by
  classical
  let ceiling := Finset.univ.sup (fun visit => rank (trace.receipt visit))
  have below (visit : Visit) : rank (trace.receipt visit) ≤ ceiling := by
    exact Finset.le_sup (f := fun visit => rank (trace.receipt visit)) (Finset.mem_univ visit)
  have go : ∀ distance visit, ceiling-rank (trace.receipt visit) = distance →
      trace.Reachable roots visit := by
    intro distance
    induction distance using Nat.strong_induction_on with
    | ind distance ih =>
      intro visit eqDistance
      have member : trace.receipt visit ∈ trace.receipts := by
        simp only [receipts, Multiset.mem_sum, Multiset.mem_singleton]
        exact ⟨visit, Finset.mem_univ _, rfl⟩
      rw [← balanced] at member
      rcases Multiset.mem_add.mp member with root | call
      · exact .root root
      · have : ∃ parent, trace.receipt visit ∈ trace.children parent := by
          simpa [calls, Multiset.mem_sum] using call
        obtain ⟨parent, child⟩ := this
        have step := decreases parent (trace.receipt visit) child
        have parentBound := below parent
        apply Reachable.child (parent := parent) _ child
        apply ih (ceiling-rank (trace.receipt parent))
        · omega
        · rfl
  intro visit
  exact go _ visit rfl

end Trace

/-- Typed rules compose for any independently specified semantic predicate. -/
theorem Derives.sound {Local : Msg → List Msg → Prop} {Accepts : Msg → Prop}
    (step : ∀ message children, Local message children →
      (∀ child ∈ children, Accepts child) → Accepts message)
    {message : Msg} (derivation : Derives Local message) : Accepts message := by
  induction derivation with
  | step rule children ih => exact step _ _ rule ih

end RCSModel.XMSS.CallTrees
