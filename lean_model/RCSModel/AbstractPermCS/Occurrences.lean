module

public import RCSModel.XMSS.TaggedTrace
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An occurrence records its component, visit and port separately. A unique
message in total balance cannot be consumed by two different occurrences. -/

@[expose] public section
namespace RCSModel.AbstractPermCS

variable {Msg : Type} {n : Nat} {program : Program Msg n}

abbrev ReceiveOccurrence (trace : Trace program) :=
  Sigma (fun component : Fin n => Fin (trace.n_cmp_inst component) × Fin (program component).n_receive)

instance (trace : Trace program) : Fintype (ReceiveOccurrence trace) := by
  exact Sigma.instFintype

def ReceiveOccurrence.message {trace : Trace program} (occurrence : ReceiveOccurrence trace) : Msg :=
  (trace.ports occurrence.1 occurrence.2.1).receive occurrence.2.2

def ReceiveOccurrence.visit {trace : Trace program} (occurrence : ReceiveOccurrence trace) :
    Sigma (fun component : Fin n => Fin (trace.n_cmp_inst component)) := ⟨occurrence.1,occurrence.2.1⟩

theorem ReceiveOccurrence.eq_of_visit_port {trace : Trace program} (a b : ReceiveOccurrence trace)
    (same : a.visit = b.visit) (port : a.2.2.val = b.2.2.val) : a = b := by
  rcases a with ⟨i,j,p⟩
  rcases b with ⟨k,l,q⟩
  change (⟨i,j⟩ : Sigma (fun component : Fin n => Fin (trace.n_cmp_inst component))) = ⟨k,l⟩ at same
  cases same
  have ports : p = q := Fin.ext port
  cases ports
  rfl

abbrev SendOccurrence (trace : Trace program) :=
  Sigma (fun component : Fin n => Fin (trace.n_cmp_inst component) × Fin (program component).n_send)

instance (trace : Trace program) : Fintype (SendOccurrence trace) := Sigma.instFintype

def SendOccurrence.message {trace : Trace program} (occurrence : SendOccurrence trace) : Msg :=
  (trace.ports occurrence.1 occurrence.2.1).send occurrence.2.2

def SendOccurrence.visit {trace : Trace program} (occurrence : SendOccurrence trace) :
    Sigma (fun component : Fin n => Fin (trace.n_cmp_inst component)) := ⟨occurrence.1,occurrence.2.1⟩

theorem Trace.count_receives [DecidableEq Msg] (trace : Trace program) (message : Msg) :
    trace.internalReceives.count message =
      ∑ occurrence : ReceiveOccurrence trace, if occurrence.message = message then 1 else 0 := by
  simp only [Trace.internalReceives,Multiset.count_sum',ReceiveOccurrence,
    Fintype.sum_sigma,Fintype.sum_prod_type,ReceiveOccurrence.message,Multiset.count_singleton]
  simp only [eq_comm]

theorem Trace.count_sends [DecidableEq Msg] (trace : Trace program) (message : Msg) :
    trace.internalSends.count message =
      ∑ occurrence : SendOccurrence trace, if occurrence.message = message then 1 else 0 := by
  simp only [Trace.internalSends,Multiset.count_sum',SendOccurrence,
    Fintype.sum_sigma,Fintype.sum_prod_type,SendOccurrence.message,Multiset.count_singleton]
  simp only [eq_comm]

theorem sum_at_most_one_unique {I : Type} [Fintype I] (weight : I → Nat)
    (bound : ∑ i, weight i ≤ 1) {a b : I} (ha : 1 ≤ weight a) (hb : 1 ≤ weight b) : a = b := by
  classical
  by_contra different
  have le : weight a+weight b ≤ ∑ i,weight i := by
    calc
      weight a+weight b = ∑ i ∈ ({a,b} : Finset I), weight i := (Finset.sum_pair different).symm
      _ ≤ ∑ i,weight i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
  omega

/-- The dependent occurrence equality identifies all three indices, not just
the message value. No root tree or independent call-tree assumption is used. -/
theorem Trace.receipt_unique [DecidableEq Msg] (trace : Trace program)
    (message : Msg) (bound : trace.internalReceives.count message ≤ 1)
    (a b : ReceiveOccurrence trace) (ha : a.message = message) (hb : b.message = message) : a = b := by
  rw [trace.count_receives message] at bound
  apply sum_at_most_one_unique (fun occurrence : ReceiveOccurrence trace =>
    if occurrence.message = message then 1 else 0) bound
  · simp [ha]
  · simp [hb]

theorem Trace.receive_count_le_one [DecidableEq Msg] (trace : Trace program) (message : Msg)
    (unique : ∀ a b : ReceiveOccurrence trace, a.message = message → b.message = message → a = b) :
    trace.internalReceives.count message ≤ 1 := by
  classical
  rw [trace.count_receives message]
  by_cases found : ∃ a : ReceiveOccurrence trace, a.message = message
  · obtain ⟨a,ha⟩ := found
    rw [Finset.sum_eq_single a]
    · simp [ha]
    · intro b _ different
      have notEqual : b.message ≠ message := fun equal => different (unique b a equal ha)
      simp [notEqual]
    · intro outside
      exact False.elim (outside (Finset.mem_univ _))
  · have absent (a : ReceiveOccurrence trace) : a.message ≠ message := fun equal => found ⟨a,equal⟩
    simp [absent]

theorem Trace.filtered_receipt_unique [DecidableEq Msg] (trace : Trace program)
    (predicate : Msg → Prop) [DecidablePred predicate]
    (unique : (trace.internalReceives.filter predicate).Nodup)
    (a b : ReceiveOccurrence trace) (selected : predicate a.message) (same : a.message = b.message) : a = b := by
  have count := Multiset.nodup_iff_count_le_one.mp unique a.message
  rw [Multiset.count_filter_of_pos selected] at count
  exact trace.receipt_unique a.message count a b rfl same.symm

theorem Satisfies.send_count_le_receives [DecidableEq Msg] {trace : Trace program} {statement : Statement Msg}
    (valid : Satisfies program statement trace) (noPublicReceive : statement.publicReceive = 0) (message : Msg) :
    trace.internalSends.count message ≤ trace.internalReceives.count message := by
  have count : statement.publicSend.count message+trace.internalSends.count message =
      statement.publicReceive.count message+trace.internalReceives.count message := by
    simpa only [Multiset.count_add,Trace.internalSends,Trace.internalReceives] using
      congrArg (Multiset.count message) valid.2
  rw [noPublicReceive,Multiset.count_zero,zero_add] at count
  omega

theorem Trace.send_unique [DecidableEq Msg] (trace : Trace program)
    (message : Msg) (bound : trace.internalSends.count message ≤ 1)
    (a b : SendOccurrence trace) (ha : a.message = message) (hb : b.message = message) : a = b := by
  rw [trace.count_sends message] at bound
  apply sum_at_most_one_unique (fun occurrence : SendOccurrence trace =>
    if occurrence.message = message then 1 else 0) bound
  · simp [ha]
  · simp [hb]

end RCSModel.AbstractPermCS
