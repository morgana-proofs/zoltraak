module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Abstract permutation constraint systems

`Satisfies` checks each component's local relation and balances sends and receives against
the public boundary. `Accepts` asks for a satisfying trace. `AcceptsWithin` also bounds
the visits to each component. Theorem `accepts_iff_exists_bound` relates the two predicates.
-/

@[expose] public section

namespace RCSModel.AbstractPermCS

structure Ports (Msg : Type*) (n_send n_receive : ℕ) where
  send : Fin n_send → Msg
  receive : Fin n_receive → Msg

structure Component (Msg : Type*) where
  n_send : ℕ
  n_receive : ℕ
  relation : Ports Msg n_send n_receive → Prop

abbrev Program (Msg : Type*) (n : ℕ) := Fin n → Component Msg

structure Statement (Msg : Type*) where
  publicSend : Multiset Msg := 0
  publicReceive : Multiset Msg := 0

variable {Msg : Type*} {n : ℕ}

structure Trace (P : Program Msg n) where
  n_cmp_inst : Fin n → ℕ
  ports : (cmp_id : Fin n) → Fin (n_cmp_inst cmp_id) →
    Ports Msg (P cmp_id).n_send (P cmp_id).n_receive

/-- Every visit satisfies its local relation, and each message balances with multiplicity. -/
def Satisfies (P : Program Msg n) (s : Statement Msg) (tr : Trace P) : Prop :=
  (∀ cmp_id inst_id, (P cmp_id).relation (tr.ports cmp_id inst_id)) ∧
  s.publicSend + (∑ cmp_id, ∑ inst_id, ∑ port, {(tr.ports cmp_id inst_id).send port}) =
    s.publicReceive + (∑ cmp_id, ∑ inst_id, ∑ port, {(tr.ports cmp_id inst_id).receive port})

def Accepts (P : Program Msg n) (s : Statement Msg) : Prop :=
  ∃ tr : Trace P, Satisfies P s tr

/-- Each component may have up to `max_cmp_inst` instances in the trace. -/
def AcceptsWithin (P : Program Msg n) (max_cmp_inst : ℕ) (s : Statement Msg) : Prop :=
  ∃ tr : Trace P, (∀ cmp_id, tr.n_cmp_inst cmp_id ≤ max_cmp_inst) ∧ Satisfies P s tr

/-- A bounded satisfying trace also witnesses unrestricted acceptance. -/
theorem AcceptsWithin.accepts {P : Program Msg n} {max_cmp_inst : ℕ} {s : Statement Msg}
    (h : AcceptsWithin P max_cmp_inst s) : Accepts P s := by
  obtain ⟨tr, _, valid⟩ := h
  exact ⟨tr, valid⟩

/-- The largest component count in a finite trace bounds all its component counts. -/
theorem accepts_iff_exists_bound (P : Program Msg n) (s : Statement Msg) :
    Accepts P s ↔ ∃ k : ℕ, AcceptsWithin P k s := by
  constructor
  · rintro ⟨tr, valid⟩
    exact ⟨Finset.univ.sup tr.n_cmp_inst, tr, fun i => Finset.le_sup (Finset.mem_univ i), valid⟩
  · rintro ⟨_, h⟩
    exact h.accepts

end RCSModel.AbstractPermCS
