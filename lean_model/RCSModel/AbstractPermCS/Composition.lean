module

public import RCSModel.XMSS.TaggedTrace
import Mathlib.Algebra.BigOperators.Fin

/-! Assemble honest traces by joining component visits. Internal interface
messages cancel with multiplicity. The construction gives an exact visit count
for checking per-component capacity after composing a computation. -/

@[expose] public section
namespace RCSModel.AbstractPermCS

variable {Msg : Type} {n : Nat} {program : Program Msg n}

def Trace.append (p q : Trace program) : Trace program where
  n_cmp_inst c := p.n_cmp_inst c + q.n_cmp_inst c
  ports c := Fin.addCases (p.ports c) (q.ports c)

theorem Trace.append_sends (p q : Trace program) :
    (p.append q).internalSends=p.internalSends+q.internalSends := by
  unfold Trace.internalSends
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ j : Fin (p.n_cmp_inst c+q.n_cmp_inst c), ∑ k, {((p.append q).ports c j).send k}) = _
  rw [Fin.sum_univ_add]
  simp only [Trace.append,Fin.addCases_left,Fin.addCases_right]

theorem Trace.append_receives (p q : Trace program) :
    (p.append q).internalReceives=p.internalReceives+q.internalReceives := by
  unfold Trace.internalReceives
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ j : Fin (p.n_cmp_inst c+q.n_cmp_inst c), ∑ k, {((p.append q).ports c j).receive k}) = _
  rw [Fin.sum_univ_add]
  simp only [Trace.append,Fin.addCases_left,Fin.addCases_right]

/-- Join two honest subcomputations which exchange an arbitrary multiset on
their shared interface. Every send/receive on that interface is internal. -/
theorem Satisfies.compose {p q : Trace program} {input wire output : Multiset Msg}
    (left : Satisfies program ⟨input,wire⟩ p) (right : Satisfies program ⟨wire,output⟩ q) :
    Satisfies program ⟨input,output⟩ (p.append q) := by
  constructor
  · intro c v
    refine Fin.addCases (fun i => ?_) (fun i => ?_) v
    · simpa only [Trace.append,Fin.addCases_left] using left.1 c i
    · simpa only [Trace.append,Fin.addCases_right] using right.1 c i
  · change input + (p.append q).internalSends = output + (p.append q).internalReceives
    have a : input+p.internalSends=wire+p.internalReceives := left.2
    have b : wire+q.internalSends=output+q.internalReceives := right.2
    rw [Trace.append_sends,Trace.append_receives,← add_assoc,a,add_right_comm wire,b]
    ac_rfl

/-- Two subcomputations can also use entirely disjoint boundary interfaces;
the combined statement is their multiset sum. -/
theorem Satisfies.parallel {p q : Trace program} {a b : Statement Msg}
    (left : Satisfies program a p) (right : Satisfies program b q) :
    Satisfies program ⟨a.publicSend+b.publicSend,a.publicReceive+b.publicReceive⟩ (p.append q) := by
  constructor
  · intro c v
    refine Fin.addCases (fun i => ?_) (fun i => ?_) v
    · simpa only [Trace.append,Fin.addCases_left] using left.1 c i
    · simpa only [Trace.append,Fin.addCases_right] using right.1 c i
  · change _ + (p.append q).internalSends = _ + (p.append q).internalReceives
    have both := congrArg₂ (·+·) left.2 right.2
    rw [Trace.append_sends,Trace.append_receives]
    change (a.publicSend+p.internalSends)+(b.publicSend+q.internalSends) =
      (a.publicReceive+p.internalReceives)+(b.publicReceive+q.internalReceives) at both
    simpa only [add_add_add_comm a.publicSend,add_add_add_comm a.publicReceive] using both

/-- Plug an internal interface while preserving the other public messages
on both visits. A signer can consume its ROM input while performing a call. -/
theorem Satisfies.attach {p q : Trace program} {a b c d wire : Multiset Msg}
    (left : Satisfies program ⟨a,b+wire⟩ p) (right : Satisfies program ⟨wire+c,d⟩ q) :
    Satisfies program ⟨a+c,b+d⟩ (p.append q) := by
  have both := left.parallel right
  refine ⟨both.1,?_⟩
  change (a+c)+(p.append q).internalSends=(b+d)+(p.append q).internalReceives
  have joined : (a+(wire+c))+(p.append q).internalSends =
      ((b+wire)+d)+(p.append q).internalReceives := both.2
  apply add_left_cancel (a := wire)
  calc
    wire+((a+c)+(p.append q).internalSends) = (a+(wire+c))+(p.append q).internalSends := by ac_rfl
    _ = ((b+wire)+d)+(p.append q).internalReceives := joined
    _ = wire+((b+d)+(p.append q).internalReceives) := by ac_rfl

end RCSModel.AbstractPermCS
end
