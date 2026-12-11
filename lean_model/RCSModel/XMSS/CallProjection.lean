module

public import RCSModel.XMSS.CallTrees
public import RCSModel.XMSS.TaggedTrace
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma

/-! Actual PermCS traces projected to typed call derivations. Non-call buses are
filtered out with multiplicity; their own authenticity arguments remain separate. -/

@[expose] public section
namespace RCSModel.XMSS.CallProjection

open RCSModel.AbstractPermCS

variable {Msg : Type*} {n : Nat} {program : Program Msg n}
variable (isCall : Msg → Prop) [DecidablePred isCall]

structure CallReceipts (program : Program Msg n) : Prop where
  nonempty : ∀ component, 0 < (program component).n_receive
  primary : ∀ component ports, (program component).relation ports →
    isCall (ports.receive ⟨0,nonempty component⟩)
  others : ∀ component ports, (program component).relation ports →
    ∀ port, port ≠ ⟨0,nonempty component⟩ → ¬isCall (ports.receive port)

def filterHom : Multiset Msg →+ Multiset Msg where
  toFun := Multiset.filter isCall
  map_zero' := rfl
  map_add' := Multiset.filter_add _

private theorem messages_ofFn {count : Nat} (messages : Fin count → Msg) :
    (List.ofFn messages : Multiset Msg) = ∑ i, {messages i} := by
  induction count with
  | zero => simp
  | succ count ih =>
    simp [List.ofFn_succ,Fin.sum_univ_succ,ih,Multiset.singleton_add]

def projection (policy : CallReceipts isCall program) (trace : Trace program) :
    CallTrees.Trace (Msg := Msg) (Visit := Σ component,Fin (trace.n_cmp_inst component)) where
  receipt visit := (trace.ports visit.1 visit.2).receive ⟨0,policy.nonempty visit.1⟩
  children visit := (List.ofFn (trace.ports visit.1 visit.2).send).filter isCall

theorem calls_eq (policy : CallReceipts isCall program) (trace : Trace program) :
    (projection isCall policy trace).calls = trace.internalSends.filter isCall := by
  simp only [CallTrees.Trace.calls,projection,Fintype.sum_sigma,← Multiset.filter_coe,messages_ofFn]
  change (∑ component,∑ instanceId,filterHom isCall (∑ port,{(trace.ports component instanceId).send port})) =
    filterHom isCall (∑ component,∑ instanceId,∑ port,{(trace.ports component instanceId).send port})
  simp only [map_sum]

theorem receipts_eq (policy : CallReceipts isCall program) (trace : Trace program)
    (localValid : ∀ component instanceId,(program component).relation (trace.ports component instanceId)) :
    (projection isCall policy trace).receipts = trace.internalReceives.filter isCall := by
  have one component instanceId :
      filterHom isCall (∑ port,{(trace.ports component instanceId).receive port}) =
        {(trace.ports component instanceId).receive ⟨0,policy.nonempty component⟩} := by
    rw [map_sum]
    change (∑ port,({(trace.ports component instanceId).receive port} : Multiset Msg).filter isCall) = _
    simp only [Multiset.filter_singleton]
    rw [Finset.sum_eq_single (⟨0,policy.nonempty component⟩ : Fin (program component).n_receive)]
    · simp [policy.primary component _ (localValid component instanceId)]
    · intro port _ different
      simp [policy.others component _ (localValid component instanceId) port different]
    · simp
  simp only [CallTrees.Trace.receipts,projection,Fintype.sum_sigma]
  change (∑ component,∑ instanceId,{(trace.ports component instanceId).receive ⟨0,policy.nonempty component⟩}) =
    filterHom isCall (∑ component,∑ instanceId,∑ port,{(trace.ports component instanceId).receive port})
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro component _
  apply Finset.sum_congr rfl
  intro instanceId _
  exact (one component instanceId).symm

/-- A real satisfying trace has balanced call receipts once its non-call boundary
and secondary receipts have been removed by checked tag policies. -/
theorem balanced (policy : CallReceipts isCall program) {statement : Statement Msg}
    (trace : Trace program) (valid : Satisfies program statement trace)
    (boundary : statement.publicReceive.filter isCall = 0) :
    (projection isCall policy trace).Balanced (statement.publicSend.filter isCall) := by
  have balance := valid.filtered isCall
  rw [boundary,zero_add,← calls_eq isCall policy trace,← receipts_eq isCall policy trace valid.1] at balance
  exact balance

end RCSModel.XMSS.CallProjection
