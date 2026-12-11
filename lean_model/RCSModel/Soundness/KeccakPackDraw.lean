module

public import RCSModel.Soundness.KeccakDraw

/-! The first packed coordinate is sampled privately and leaves the ordinary
state unchanged. All subsequent pack coordinates are ordinary/χ joint draws. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakCoupled

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone SharedChallenge
open scoped ENNReal

theorem solo_run (st : RoundState) (v factor : E) :
    (drawChi true true false v (some factor)).run st = (do
      let msg ← sumcheckRoundPoly 3 v (some factor)
      let r ← VerifierProgram.sampleChallenge
      return ((r,polyEval msg r),st)) := by
  simp only [drawChi,Bool.not_true,Bool.or_true,ite_true,Option.isSome_some,
    StateT.run_bind,StateT.run_liftM,StateT.run_pure,bind_assoc,pure_bind]

noncomputable def soloPack {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (slots : OrdinarySlots β)
    (st : RoundState) (reachable : slots.reachable st) (v factor : E) (last : β → Polynomial E)
    (carry : β → Prop) (degree : ∀ q, (last q).natDegree ≤ 3) (budget : (L:ENNReal)*errE 3 ≤ ε) :
    Spec ((drawChi true true false v (some factor)).run st)
      (Doomed C (fun q ↦ slots.holds st q ∧ Relation (.equality factor) v (last q) ∧ carry q))
      (fun out hist ↦ Intact slots st out.2 ∧ Doomed C
        (fun q ↦ slots.holds out.2 q ∧ out.1.2 = (last q).eval out.1.1 ∧ carry q) hist) ε 0 0 := by
  rw [solo_run]
  let here := fun q ↦ slots.holds st q ∧ Relation (.equality factor) v (last q) ∧ carry q
  refine (roundSpec stable here budget 3 (by decide) v (some factor)).bind' fun msg ↦ ?_
  by_cases accepted : msg.length = 3 ∧ RoundSplit (some factor) v (polyEval msg 0) (polyEval msg 1)
  · let kept := fun q ↦ slots.holds st q ∧ carry q
    have sample := SharedChallenge.specification (T := 0) (ε := ε) (degree := 3) stable size kept
      (fun _ : Unit ↦ Mode.equality factor) (fun _ ↦ v) (fun _ ↦ listPoly msg) (fun q _ ↦ last q)
      (fun _ ↦ by simpa only [Relation,eval_listPoly] using accepted.2)
      (fun _ ↦ (natDegree_listPoly _).trans (by rw [accepted.1]; decide)) (fun q _ ↦ degree q)
    simp only [add_zero] at sample
    refine (sample.mono (fun _ h ↦ Doomed.mono h.2.2 fun q ⟨a,ord,other⟩ ↦ ⟨ord,a (),other⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r ↦ ?_
    exact (Spec.ret ((r,polyEval msg r),st)).mono (fun _ doom ↦
      ⟨⟨reachable,rfl⟩,Doomed.mono doom fun q ⟨ord,value,other⟩ ↦
        ⟨fun _ ↦ by simpa only [eval_listPoly] using value,ord,other⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ h ↦ accepted ⟨h.1,h.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

noncomputable def packDraw {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (slots : OrdinarySlots β)
    (st : RoundState) (reachable : slots.reachable st) (first : Bool) (v factor : E)
    (last : β → Polynomial E) (carry : β → Prop) (degree : ∀ q, (last q).natDegree ≤ 3)
    (budget : (L:ENNReal)*errE 3 ≤ ε) :
    Spec ((drawChi true first false v (some factor)).run st)
      (Doomed C (fun q ↦ slots.holds st q ∧ Relation (.equality factor) v (last q) ∧ carry q))
      (fun out hist ↦ Intact slots st out.2 ∧ Doomed C
        (fun q ↦ slots.holds out.2 q ∧ out.1.2 = (last q).eval out.1.1 ∧ carry q) hist) ε 0 0 := by
  cases first with
  | true => exact soloPack stable size slots st reachable v factor last carry degree budget
  | false =>
    exact activeStep stable size slots st reachable v (some factor) last carry degree
      (by simpa only [add_zero] using discount_le (grindingBits 3) budget)

end RCSModel.Soundness.KeccakCoupled
end
