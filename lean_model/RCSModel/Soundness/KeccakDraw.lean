module

public import RCSModel.Soundness.KeccakCoupledRound
public import Mathlib.Data.List.TakeWhile

/-! The exact native scheduling of a Keccak draw. A pack draw shares its
challenge after the half coordinate. Before a wire draw the verifier consumes
the remaining instance and component coordinates in their original order. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakCoupled

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone SharedChallenge
open scoped ENNReal

def flush (coords : List Coordinate) : Checks PUnit :=
  forIn coords PUnit.unit fun _ _ ↦ do
    let _ ← commonRound none
    return .yield PUnit.unit

def FlushActive {β : Type} (slots : OrdinarySlots β) : Prop :=
  ∀ st, slots.reachable st → ∀ c tail, st.pending = c::tail → c.axis ≠ .row →
    (pairs st).any Prod.fst = true

theorem wire_draw (st : RoundState) (v : E) :
    (drawChi true false true v none).run st = (do
      let res ← (flush (st.pending.takeWhile (fun c ↦ c.axis != .row))).run st
      (commonRound (some (v,none))).run res.2) := by
  simp only [drawChi,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,ite_true,
    StateT.run_bind,StateT.run_get,pure_bind,flush]

noncomputable def flushWhenSpec {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (slots : OrdinarySlots β)
    (eligible : Coordinate → Prop) (active : ∀ st, slots.reachable st → ∀ c tail, st.pending = c::tail →
      eligible c → (pairs st).any Prod.fst = true)
    (carry : β → Prop) (budget : (L:ENNReal)*errE 3 ≤ ε) (coords tail : List Coordinate) (st : RoundState)
    (reachable : slots.reachable st) (schedule : st.pending = coords++tail)
    (eligibleCoords : ∀ c ∈ coords, eligible c) :
    Spec ((flush coords).run st) (Doomed C (fun q ↦ slots.holds st q ∧ carry q))
      (fun out hist ↦ Intact slots st out.2 ∧ out.2.pending = tail ∧
        Doomed C (fun q ↦ slots.holds out.2 q ∧ carry q) hist) ε 0 0 := by
  induction coords generalizing st with
  | nil =>
    simp only [flush,List.forIn_nil,StateT.run_pure]
    exact (Spec.ret (PUnit.unit,st)).mono
      (fun _ doom ↦ ⟨⟨reachable,rfl⟩,by simpa using schedule,doom⟩) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl
  | cons coord rest ih =>
    simp only [flush,List.forIn_cons,bind_assoc,pure_bind,StateT.run_bind]
    have head := active st reachable coord (rest++tail) schedule (eligibleCoords coord (.head _))
    have full := ordinaryStep (ε := ε) (T := 0) stable size slots st reachable head carry
      (by simpa only [add_zero] using discount_le (grindingBits 3) budget)
    refine (ProgramSpec.withPossible full).bind' fun res ↦ ?_
    by_cases next : slots.reachable res.2 ∧ res.2.pending = rest++tail ∧ res.2.advice = st.advice
    · apply (ih res.2 next.1 next.2.1 (fun c hc ↦ eligibleCoords c (.tail _ hc))).mono
      · exact fun _ h ↦ h.2.2.2
      · exact fun _ _ h ↦ ⟨⟨h.1.reachable,h.1.advice.trans next.2.2⟩,h.2⟩
      all_goals exact le_rfl
    · apply Spec.dead.mono (hε := le_rfl) (hL := zero_le) (hT := le_rfl)
      · intro _ h
        exact next ⟨h.2.1.reachable,by rw [h.2.2.1,schedule]; rfl,h.2.1.advice⟩
      · exact fun _ _ h ↦ h

noncomputable def flushSpec {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (slots : OrdinarySlots β) (active : FlushActive slots)
    (carry : β → Prop) (budget : (L:ENNReal)*errE 3 ≤ ε) (coords tail : List Coordinate) (st : RoundState)
    (reachable : slots.reachable st) (schedule : st.pending = coords++tail)
    (nonrow : ∀ c ∈ coords, c.axis ≠ .row) :
    Spec ((flush coords).run st) (Doomed C (fun q ↦ slots.holds st q ∧ carry q))
      (fun out hist ↦ Intact slots st out.2 ∧ out.2.pending = tail ∧
        Doomed C (fun q ↦ slots.holds out.2 q ∧ carry q) hist) ε 0 0 :=
  flushWhenSpec stable size slots (fun c ↦ c.axis ≠ .row) active carry budget coords tail st reachable schedule nonrow

noncomputable def wireStep {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (slots : OrdinarySlots β) (active : FlushActive slots)
    (st : RoundState) (reachable : slots.reachable st) (v : E) (carry : β → Prop)
    (last : β → Polynomial E) (degree : ∀ q, (last q).natDegree ≤ 3) (budget : (L:ENNReal)*errE 3 ≤ ε) :
    Spec ((drawChi true false true v none).run st)
      (Doomed C (fun q ↦ slots.holds st q ∧ Relation .plain v (last q) ∧ carry q))
      (fun out hist ↦ Intact slots st out.2 ∧
        Doomed C (fun q ↦ slots.holds out.2 q ∧ out.1.2 = (last q).eval out.1.1 ∧ carry q) hist) ε 0 0 := by
  rw [wire_draw]
  let pred := fun c : Coordinate ↦ c.axis != .row
  let kept := fun q ↦ Relation .plain v (last q) ∧ carry q
  have abc := flushSpec stable size slots active kept budget (st.pending.takeWhile pred)
    (st.pending.dropWhile pred) st reachable (List.takeWhile_append_dropWhile.symm)
    (fun c h ↦ by simpa [pred] using List.mem_takeWhile_imp h)
  refine abc.bind' fun res ↦ ?_
  by_cases ready : Intact slots st res.2
  · apply (activeStep (ε := ε) (T := 0) stable size slots res.2 ready.reachable v none last carry degree
      (by simpa only [add_zero] using discount_le (grindingBits 3) budget)).mono
    · exact fun _ h ↦ h.2.2
    · exact fun _ _ h ↦ ⟨ready.trans h.1,h.2⟩
    all_goals exact le_rfl
  · exact Spec.dead.mono (fun _ h ↦ ready h.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end RCSModel.Soundness.KeccakCoupled
end
