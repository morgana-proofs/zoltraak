module

public import RCSModel.Recursive.ComponentsPorts
public import RCSModel.Recursive.ComponentsArithmetic

/-! Receipts are recovered from the actual balanced trace, with multiplicity.
No call-tree or traversal witness is supplied as an additional hypothesis. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def TraceReceived {Msg : Type} {n : Nat} {program : AbstractPermCS.Program Msg n}
    (trace : AbstractPermCS.Trace program) (message : Msg) : Prop :=
  ∃ component visit port, (trace.ports component visit).receive port = message

theorem receive_of_public {Msg : Type} {n : Nat} {program : AbstractPermCS.Program Msg n}
    {statement : AbstractPermCS.Statement Msg} (trace : AbstractPermCS.Trace program)
    (valid : AbstractPermCS.Satisfies program statement trace)
    (noPublicReceive : statement.publicReceive = 0) (message : Msg)
    (boundaryMember : message ∈ statement.publicSend) :
    ∃ component visit port, (trace.ports component visit).receive port = message := by
  have member : message ∈ statement.publicSend +
      (∑ c, ∑ i, ∑ p, ({(trace.ports c i).send p} : Multiset Msg)) := Multiset.mem_add.mpr (.inl boundaryMember)
  rw [valid.2, noPublicReceive, zero_add] at member
  simpa only [Multiset.mem_sum, Finset.mem_univ, true_and,
    Multiset.mem_singleton, eq_comm] using member

theorem receive_of_send {Msg : Type} {n : Nat} {program : AbstractPermCS.Program Msg n}
    {statement : AbstractPermCS.Statement Msg} (trace : AbstractPermCS.Trace program)
    (valid : AbstractPermCS.Satisfies program statement trace)
    (noPublicReceive : statement.publicReceive = 0) (component : Fin n)
    (visit : Fin (trace.n_cmp_inst component)) (port : Fin (program component).n_send) :
    ∃ next nextVisit input, (trace.ports next nextVisit).receive input =
      (trace.ports component visit).send port := by
  let message := (trace.ports component visit).send port
  have localMember : message ∈ (∑ c, ∑ i, ∑ p, ({(trace.ports c i).send p} : Multiset Msg)) := by
    simp only [Multiset.mem_sum, Finset.mem_univ, true_and, Multiset.mem_singleton]
    exact ⟨component,visit,port,rfl⟩
  have member : message ∈ statement.publicSend +
      (∑ c, ∑ i, ∑ p, ({(trace.ports c i).send p} : Multiset Msg)) := Multiset.mem_add.mpr (.inr localMember)
  rw [valid.2, noPublicReceive, zero_add] at member
  simpa only [Multiset.mem_sum, Finset.mem_univ, true_and,
    Multiset.mem_singleton, eq_comm] using member

end RCSModel.Recursive.Components
