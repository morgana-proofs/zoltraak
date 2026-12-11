module

public import RCSModel.XMSS.LeafPredecessors

/-! Unique WOTS block and terminal visits at a given signer token. A strong
induction handles all trace occurrences, including disconnected ones. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem LeafExecution.block_unique {source : CheckedProgram} (r : LeafExecution source) (u : Nat)
    (a b : ReceiveOccurrence r.trace) (ha : r.call 9 u a.message) (hb : r.call 9 u b.message) : a=b := by
  have width := r.width
  induction u using Nat.strong_induction_on generalizing a b with
  | ind u ih =>
    apply r.valid.receive_key_unique _ (r.internal_call 9 (by decide) _ u) _ a b ha hb
    intro x y hx hy
    have prev (o : SendOccurrence r.trace) (h : r.call 9 u o.message) :
        (u%8=0 ∧ Nonempty (InputOf (r := r) o 1 8 (u/32))) ∨
        (0<u ∧ u%8≠0 ∧ Nonempty (InputOf (r := r) o 10 9 (u-1))) := by
      have location := leaf_call_origins r.cert r.origins (by omega) r.valid 1 o h.1 h.2.1
      change (o.1.val,o.2.2.val) ∈ [(8,1),(9,10)] at location
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at location
      rcases location with ⟨id,slot⟩ | ⟨id,slot⟩
      · exact .inl (r.initial_origin o id slot u h.2.2)
      · obtain ⟨positive,whenNine,previous⟩ := r.block_origin o id slot u 9 h.2.1 h.2.2
        exact .inr ⟨positive,whenNine rfl,previous⟩
    rcases prev x hx with ⟨zero,⟨px⟩⟩ | ⟨positive,nonzero,⟨px⟩⟩
    · rcases prev y hy with ⟨_,⟨py⟩⟩ | ⟨_,nonzero,_⟩
      · exact px.same py (r.entry_unique _ _ _ px.received py.received)
      · exact False.elim (nonzero zero)
    · rcases prev y hy with ⟨zero,_⟩ | ⟨_,_,⟨py⟩⟩
      · exact False.elim (nonzero zero)
      · exact px.same py (ih (u-1) (by omega) _ _ px.received py.received)

theorem LeafExecution.terminal_unique {source : CheckedProgram} (r : LeafExecution source) (u : Nat)
    (a b : ReceiveOccurrence r.trace) (ha : r.call 10 u a.message) (hb : r.call 10 u b.message) : a=b := by
  have width := r.width
  apply r.valid.receive_key_unique _ (r.internal_call 10 (by decide) _ u) _ a b ha hb
  intro x y hx hy
  have prev (o : SendOccurrence r.trace) (h : r.call 10 u o.message) :
      Nonempty (InputOf (r := r) o 10 9 (u-1)) := by
    have location := leaf_call_origins r.cert r.origins (by omega) r.valid 2 o h.1 h.2.1
    change (o.1.val,o.2.2.val) ∈ [(9,10)] at location
    simp only [List.mem_singleton,Prod.mk.injEq] at location
    exact (r.block_origin o location.1 location.2 u 10 h.2.1 h.2.2).2.2
  obtain ⟨px⟩ := prev x hx
  obtain ⟨py⟩ := prev y hy
  exact px.same py (r.block_unique _ _ _ px.received py.received)

end RCSModel.XMSS.Production
end
