module

public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Logic.Relation

/-! A start of a finite, balanced message channel reaches a terminal.
For HASH, one relay visit is a header sponge block. Other visits may form
disconnected cycles and several visits may publish the same message. -/
@[expose] public section
namespace RCSModel.Recursive

theorem reachable_terminal {Msg Visit : Type*} (starts terminals : Multiset Msg)
    (visits : Multiset Visit) (input output : Visit → Msg)
    (balance : starts + visits.map output = terminals + visits.map input)
    {start : Msg} (actual : start ∈ starts) :
    ∃ terminal ∈ terminals, Relation.ReflTransGen
      (fun a b ↦ ∃ v ∈ visits, input v = a ∧ output v = b) start terminal := by
  classical
  let reachable := Relation.ReflTransGen
    (fun a b ↦ ∃ v ∈ visits, input v = a ∧ output v = b) start
  have startsPositive : 0 < starts.countP reachable :=
    Multiset.countP_pos.mpr ⟨start,actual,Relation.ReflTransGen.refl⟩
  have forwards : (visits.filter fun v ↦ reachable (input v)) ≤
      visits.filter fun v ↦ reachable (output v) := by
    apply Multiset.le_filter.mpr
    refine ⟨Multiset.filter_le _ _,?_⟩
    intro v hv
    obtain ⟨real,atInput⟩ := Multiset.mem_filter.mp hv
    exact atInput.tail ⟨v,real,rfl,rfl⟩
  have counts := congrArg (Multiset.countP reachable) balance
  simp only [Multiset.countP_add,Multiset.countP_map] at counts
  have outputs := Multiset.card_le_card forwards
  exact Multiset.countP_pos.mp (show 0 < terminals.countP reachable by omega)

end RCSModel.Recursive
