module

public import RCSModel.AbstractPermCS.Occurrences
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Count occurrences matching a partial message key. The remaining words can
differ. In particular, uniqueness of an ordinary call identified by a state
token concerns occurrences, even before its rate and state payloads are known. -/

@[expose] public section
namespace RCSModel.AbstractPermCS

variable {Msg : Type} {n : Nat} {program : Program Msg n}

theorem Trace.countP_receives (trace : Trace program) (key : Msg → Prop) [DecidablePred key] :
    trace.internalReceives.countP key =
      ∑ o : ReceiveOccurrence trace, if key o.message then 1 else 0 := by
  change Multiset.countPAddMonoidHom key _ = _
  simp only [Trace.internalReceives,map_sum,ReceiveOccurrence,Fintype.sum_sigma,Fintype.sum_prod_type,
    ReceiveOccurrence.message,Multiset.coe_countPAddMonoidHom]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases matchKey : key ((trace.ports i j).receive k) <;>
    simp [← Multiset.cons_zero,Multiset.countP_cons,matchKey]

theorem Trace.countP_sends (trace : Trace program) (key : Msg → Prop) [DecidablePred key] :
    trace.internalSends.countP key =
      ∑ o : SendOccurrence trace, if key o.message then 1 else 0 := by
  change Multiset.countPAddMonoidHom key _ = _
  simp only [Trace.internalSends,map_sum,SendOccurrence,Fintype.sum_sigma,Fintype.sum_prod_type,
    SendOccurrence.message,Multiset.coe_countPAddMonoidHom]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases matchKey : key ((trace.ports i j).send k) <;>
    simp [← Multiset.cons_zero,Multiset.countP_cons,matchKey]

theorem Trace.receive_key_unique (trace : Trace program) (key : Msg → Prop) [DecidablePred key]
    (bound : trace.internalReceives.countP key ≤ 1)
    (a b : ReceiveOccurrence trace) (ha : key a.message) (hb : key b.message) : a=b := by
  rw [trace.countP_receives] at bound
  apply sum_at_most_one_unique (fun o : ReceiveOccurrence trace => if key o.message then 1 else 0) bound
  · simp [ha]
  · simp [hb]

/-- A unique internal producer and no public producer give a unique consuming
occurrence, irrespective of how many distinct payloads satisfy the key. -/
theorem Satisfies.receive_key_unique {trace : Trace program} {statement : Statement Msg}
    (valid : Satisfies program statement trace) (key : Msg → Prop) [DecidablePred key]
    (noPublic : statement.publicSend.countP key = 0)
    (oneSender : ∀ a b : SendOccurrence trace, key a.message → key b.message → a=b)
    (a b : ReceiveOccurrence trace) (ha : key a.message) (hb : key b.message) : a=b := by
  classical
  have bound : trace.internalSends.countP key ≤ 1 := by
    rw [trace.countP_sends]
    by_cases used : ∃ o : SendOccurrence trace, key o.message
    · obtain ⟨o,ho⟩ := used
      rw [Finset.sum_eq_single o]
      · simp [ho]
      · intro p _ different
        simp [show ¬key p.message from fun h => different (oneSender p o h ho)]
      · simp
    · have absent (o : SendOccurrence trace) : ¬key o.message := fun h => used ⟨o,h⟩
      simp [absent]
  have amounts : statement.publicSend.countP key + trace.internalSends.countP key =
      statement.publicReceive.countP key + trace.internalReceives.countP key := by
    simpa only [Trace.internalSends,Trace.internalReceives,Multiset.countP_add] using
      congrArg (Multiset.countP key) valid.2
  exact trace.receive_key_unique key (by omega) a b ha hb

end RCSModel.AbstractPermCS
end
