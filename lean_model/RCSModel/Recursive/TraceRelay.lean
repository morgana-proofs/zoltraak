module

public import RCSModel.Recursive.HeaderWalk
public import RCSModel.AbstractPermCS

/-! Project an actual trace onto a tagged channel. A distinguished relay
component consumes and produces one message per visit. From any other
component's send there is a finite sequence of real relay visits ending at
a receipt outside the relay. -/
@[expose] public section
namespace RCSModel.Recursive

private def filterMessages {Msg : Type} (p : Msg → Prop) [DecidablePred p] :
    Multiset Msg →+ Multiset Msg where
  toFun := Multiset.filter p
  map_zero' := Multiset.filter_zero _
  map_add' := Multiset.filter_add _

private theorem select_one {Msg : Type} (p : Msg → Prop) [DecidablePred p]
    (f : Fin n → Msg) (chosen : Fin n) (unique : ∀ i, p (f i) ↔ i = chosen) :
    filterMessages p (∑ i, {f i}) = {f chosen} := by
  rw [map_sum,Finset.sum_eq_single chosen]
  · change (Multiset.filter p {f chosen}) = _
    simp [Multiset.filter_singleton,(unique _).mpr rfl]
  · intro i _ other
    change (Multiset.filter p {f i}) = _
    have absent : ¬p (f i) := fun h ↦ other ((unique i).mp h)
    simp [Multiset.filter_singleton,absent]
  · simp

private theorem singleton_sum {Msg : Type} (f : Fin n → Msg) :
    (∑ i, {f i} : Multiset Msg) = (Finset.univ : Finset (Fin n)).val.map f := by
  change ((Finset.univ : Finset (Fin n)).val.map fun i ↦ ({f i} : Multiset Msg)).sum = _
  simpa only [Multiset.map_map,Function.comp_def] using
    Multiset.sum_map_singleton ((Finset.univ : Finset (Fin n)).val.map f)

theorem trace_relay_terminal {Msg : Type} {n : Nat} {program : AbstractPermCS.Program Msg n}
    {statement : AbstractPermCS.Statement Msg} (tr : AbstractPermCS.Trace program)
    (valid : AbstractPermCS.Satisfies program statement tr) (closed : statement.publicReceive = 0)
    (p : Msg → Prop) (relay : Fin n) (input : Fin (program relay).n_receive) (output : Fin (program relay).n_send)
    (inputOnly : ∀ v i, p ((tr.ports relay v).receive i) ↔ i = input)
    (outputOnly : ∀ v o, p ((tr.ports relay v).send o) ↔ o = output)
    (source : Fin n) (external : source ≠ relay) (visit : Fin (tr.n_cmp_inst source))
    (slot : Fin (program source).n_send) (selected : p ((tr.ports source visit).send slot)) :
    ∃ (sink : Fin n) (v : Fin (tr.n_cmp_inst sink)) (k : Fin (program sink).n_receive),
      sink ≠ relay ∧ p ((tr.ports sink v).receive k) ∧ Relation.ReflTransGen
        (fun a b ↦ ∃ j, (tr.ports relay j).receive input = a ∧ (tr.ports relay j).send output = b)
        ((tr.ports source visit).send slot) ((tr.ports sink v).receive k) := by
  classical
  let s := fun i ↦ filterMessages p (∑ j, ∑ u, ({(tr.ports i j).send u} : Multiset Msg))
  let t := fun i ↦ filterMessages p (∑ j, ∑ u, ({(tr.ports i j).receive u} : Multiset Msg))
  let others := Finset.univ.erase relay
  let vs := (Finset.univ : Finset (Fin (tr.n_cmp_inst relay))).val
  let emit := fun j ↦ (tr.ports relay j).send output
  let consume := fun j ↦ (tr.ports relay j).receive input
  have so : s relay = vs.map emit := by
    dsimp only [s]
    rw [map_sum]
    simp_rw [fun j ↦ select_one p (tr.ports relay j).send output (outputOnly j)]
    exact singleton_sum _
  have ti : t relay = vs.map consume := by
    dsimp only [t]
    rw [map_sum]
    simp_rw [fun j ↦ select_one p (tr.ports relay j).receive input (inputOnly j)]
    exact singleton_sum _
  have balance : (filterMessages p statement.publicSend + ∑ i ∈ others, s i) + vs.map emit =
      (∑ i ∈ others, t i) + vs.map consume := by
    rw [← so,← ti,add_assoc,Finset.sum_erase_add _ s (Finset.mem_univ relay),
      Finset.sum_erase_add _ t (Finset.mem_univ relay)]
    have eq := congrArg (filterMessages p) valid.2
    simpa only [closed,map_add,map_sum,map_zero,zero_add,s,t] using eq
  have beginning : ((tr.ports source visit).send slot) ∈ filterMessages p statement.publicSend + ∑ i ∈ others, s i := by
    apply Multiset.mem_add.mpr <| Or.inr ?_
    apply Multiset.mem_sum.mpr
    refine ⟨source,Finset.mem_erase.mpr ⟨external,Finset.mem_univ _⟩,Multiset.mem_filter.mpr ⟨?_,selected⟩⟩
    exact Multiset.mem_sum.mpr ⟨visit,Finset.mem_univ _,Multiset.mem_sum.mpr ⟨slot,Finset.mem_univ _,by simp⟩⟩
  obtain ⟨last,member,path⟩ := reachable_terminal _ _ vs consume emit balance beginning
  obtain ⟨sink,outside,h⟩ := Multiset.mem_sum.mp member
  obtain ⟨inside,ok⟩ := Multiset.mem_filter.mp (show last ∈ Multiset.filter p _ from h)
  obtain ⟨v,_,whereIn⟩ := Multiset.mem_sum.mp inside
  obtain ⟨k,_,atPort⟩ := Multiset.mem_sum.mp whereIn
  have eq : last = (tr.ports sink v).receive k := Multiset.mem_singleton.mp atPort
  subst last
  exact ⟨sink,v,k,(Finset.mem_erase.mp outside).1,ok,by simpa only [vs,Finset.mem_val,Finset.mem_univ,true_and,
    emit,consume] using path⟩

end RCSModel.Recursive
