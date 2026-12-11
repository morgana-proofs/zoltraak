module

public import RCSModel.AbstractPermCS.Composition

/-! Build an exact one-visit trace from a satisfying local assignment. Its
external interface consists of all of that visit's receive and send ports. -/

@[expose] public section
namespace RCSModel.AbstractPermCS

variable {Msg : Type} {n : Nat} {program : Program Msg n}

structure Visit (program : Program Msg n) where
  component : Fin n
  ports : Ports Msg (program component).n_send (program component).n_receive
  valid : (program component).relation ports

def Visit.trace (v : Visit program) : Trace program where
  n_cmp_inst i := if i=v.component then 1 else 0
  ports i j := if ident : i=v.component then ident ▸ v.ports else
    False.elim (by have bound := j.isLt; simp [ident] at bound)

noncomputable def Visit.boundary (v : Visit program) : Statement Msg where
  publicSend := ∑ p, {v.ports.receive p}
  publicReceive := ∑ p, {v.ports.send p}

theorem Visit.satisfies (v : Visit program) : Satisfies program v.boundary v.trace := by
  have sender : v.trace.internalSends=v.boundary.publicReceive := by
    unfold Trace.internalSends
    rw [Finset.sum_eq_single v.component]
    · haveI : Unique (Fin (v.trace.n_cmp_inst v.component)) := by
        simp [Visit.trace]
        infer_instance
      rw [Fintype.sum_unique]
      simp [Visit.trace,Visit.boundary]
    · intro c _ different
      apply Finset.sum_eq_zero
      intro j _
      have bound := j.isLt
      simp [Visit.trace,different] at bound
    · simp
  have receiver : v.trace.internalReceives=v.boundary.publicSend := by
    unfold Trace.internalReceives
    rw [Finset.sum_eq_single v.component]
    · haveI : Unique (Fin (v.trace.n_cmp_inst v.component)) := by
        simp [Visit.trace]
        infer_instance
      rw [Fintype.sum_unique]
      simp [Visit.trace,Visit.boundary]
    · intro c _ different
      apply Finset.sum_eq_zero
      intro j _
      have bound := j.isLt
      simp [Visit.trace,different] at bound
    · simp
  constructor
  · intro c j
    by_cases eqn : c=v.component
    · subst c
      simpa [Visit.trace] using v.valid
    · have bound := j.isLt
      simp [Visit.trace,eqn] at bound
  · change v.boundary.publicSend+v.trace.internalSends=v.boundary.publicReceive+v.trace.internalReceives
    rw [sender,receiver,add_comm]

theorem satisfies_one_visit (i : Fin n) {c : Component Msg} (identity : program i = c)
    (p : Ports Msg c.n_send c.n_receive) (valid : c.relation p) :
    ∃ t : Trace program, (∀ j, t.n_cmp_inst j = if j=i then 1 else 0) ∧
      Satisfies program ⟨∑ s, {p.receive s},∑ s, {p.send s}⟩ t := by
  subst c
  let visit : Visit program := ⟨i,p,valid⟩
  exact ⟨visit.trace,fun _ => rfl,visit.satisfies⟩

end RCSModel.AbstractPermCS
end
