module

public import RCSModel.AbstractPermCS
public import Mathlib.Data.Multiset.Filter

/-! Multiplicity-preserving projection of the actual PermCS balance onto one bus. -/

@[expose] public section
namespace RCSModel.AbstractPermCS

variable {Msg : Type*} {n : Nat} {program : Program Msg n}

noncomputable def Trace.internalSends (trace : Trace program) : Multiset Msg :=
  ∑ component, ∑ instanceId, ∑ port, {(trace.ports component instanceId).send port}

noncomputable def Trace.internalReceives (trace : Trace program) : Multiset Msg :=
  ∑ component, ∑ instanceId, ∑ port, {(trace.ports component instanceId).receive port}

/-- No uniqueness hypothesis: projection preserves every multiplicity in total balance. -/
theorem Satisfies.filtered {statement : Statement Msg} {trace : Trace program}
    (valid : Satisfies program statement trace) (predicate : Msg → Prop) [DecidablePred predicate] :
    statement.publicSend.filter predicate + trace.internalSends.filter predicate =
      statement.publicReceive.filter predicate + trace.internalReceives.filter predicate := by
  have equality := congrArg (Multiset.filter predicate) valid.2
  simpa only [Multiset.filter_add,Trace.internalSends,Trace.internalReceives] using equality

/-- A checked sender policy excludes even disconnected visits from a bus's supply. -/
theorem Trace.filtered_sends_empty (trace : Trace program) (predicate : Msg → Prop) [DecidablePred predicate]
    (policy : ∀ component instanceId port, ¬predicate ((trace.ports component instanceId).send port)) :
    trace.internalSends.filter predicate = 0 := by
  apply Multiset.filter_eq_nil.mpr
  intro message member
  simp only [Trace.internalSends,Multiset.mem_sum,Multiset.mem_singleton] at member
  obtain ⟨component,_,instanceId,_,port,_,same⟩ := member
  subst message
  exact policy component instanceId port

/-- A read-only bus with no internal sender consumes exactly the public multiset.
This is stronger than showing each receipt is merely a member of that multiset. -/
theorem Satisfies.readOnly_bus {statement : Statement Msg} {trace : Trace program}
    (valid : Satisfies program statement trace) (predicate : Msg → Prop) [DecidablePred predicate]
    (policy : ∀ component instanceId port, ¬predicate ((trace.ports component instanceId).send port))
    (boundary : statement.publicReceive.filter predicate = 0) :
    trace.internalReceives.filter predicate = statement.publicSend.filter predicate := by
  have balance := valid.filtered predicate
  rw [trace.filtered_sends_empty predicate policy,boundary,add_zero,zero_add] at balance
  exact balance.symm

end RCSModel.AbstractPermCS
