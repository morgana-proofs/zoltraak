module

public import RCSModel.Soundness.KeccakReplay
public import RCSModel.Soundness.KeccakMoves

/-! Replay of the two mutable operations in the exceptional verifier. The
ordinary challenge update ignores the advice cursor. A linear projection
can consume an untrusted scalar and appends its exact matrix functional. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakReplay

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RCSModel.Standalone KeccakCoupled

theorem program {α δ : Type} (p : Checks α) (body : RoundState → VerifierProgram δ)
    (step : RoundState → δ → α × RoundState) {inv : α → Prop}
    (shape : ∀ s d, VerifierProgramLogic.PossibleReturn (body s) d → inv (step s d).1)
    (eqn : ∀ s, p.run s = (body s >>= fun d ↦ pure (step s d)))
    (same : ∀ s, body (native s) = body s)
    (obligations : ∀ s d, s.obligations ⊆ (step s d).2.obligations)
    (update : ∀ s d, step (native s) d = ((step s d).1,native (step s d).2)) : Replays p inv := by
  intro π s t a s' t' h
  rw [eqn] at h
  obtain ⟨d,t₁,h₁,h₂⟩ := executes_seq.mp h
  obtain ⟨hout,rfl⟩ := executes_pure.mp h₂
  obtain rfl := congrArg Prod.fst hout
  obtain rfl := congrArg Prod.snd hout
  refine ⟨obligations s d,shape s d (VerifierProgramLogic.run_success_possible π (body s) t t₁ d h₁),fun _ ↦ ?_⟩
  rw [eqn,same]
  exact executes_seq.mpr ⟨d,t₁,h₁,executes_pure.mpr ⟨update s d,rfl⟩⟩

private theorem record_native (q : ChiClaim) (wire : List E) (v : E) (s : RoundState) :
    KeccakProjection.record q wire v (native s) = native (KeccakProjection.record q wire v s) := by
  cases e : q.beta <;> simp [KeccakProjection.record,e,native]

private theorem record_subset (q : ChiClaim) (wire : List E) (v : E) (s : RoundState) :
    s.obligations ⊆ (KeccakProjection.record q wire v s).obligations := by
  intro x h
  cases e : q.beta <;> simp [KeccakProjection.record,e,h]

theorem project (c : ChiClaim) (cw : c.output.length=11) (wire : List E) (lw : wire.length=11) :
    Replays (c.project c.weights wire) := by
  intro π s t v s' t' h
  have possible := VerifierProgramLogic.run_success_possible π _ t t' _ h
  obtain ⟨record,contract⟩ := KeccakDeferred.project_return c cw wire lw s s' v possible
  have cursor : t=t' := by
    cases b : c.beta with
    | none =>
      simp only [ChiClaim.project,b,StateT.run_pure] at h
      exact (executes_pure.mp h).2
    | some beta =>
      cases advice : s.advice with
      | none =>
        rw [KeccakProjection.project_computed _ _ _ _ advice] at h
        exact (executes_pure.mp h).2
      | some xs =>
        cases xs <;> simp [Executes,ChiClaim.project,b,advice,StateT.run_bind,StateT.run_get,StateT.run_set,
          StateT.run_map,VerifierProgram.bind,VerifierProgram.pure_eq,LeanVM.Protocol.Compile.run] at h
        exact congrArg Prod.snd (Option.some.inj h)
  subst s'
  refine ⟨record_subset ..,trivial,fun correct ↦ ?_⟩
  rw [KeccakProjection.project_computed _ _ _ _ rfl]
  apply executes_pure.mpr
  rw [← contract correct,record_native]
  exact ⟨rfl,cursor⟩

private def commonBody (s : RoundState) (χ : Option (E × Option E)) : VerifierProgram ((List (List E) × List E) × E) := do
  let polys ← SharedStep.readPhase s χ
  VerifierProgram.grindProofOfWork (grindingBits 3)
  let r ← VerifierProgram.sampleChallenge
  return (polys,r)

theorem common (χ : Option (E × Option E)) : Replays (commonRound χ) := by
  let step := fun (s : RoundState) (d : (List (List E) × List E) × E) ↦
    ((d.2,polyEval d.1.2 d.2),SharedStep.update s d.1.1 d.2)
  apply program (commonRound χ) (fun s ↦ commonBody s χ) step (fun _ _ _ ↦ trivial)
  · intro s
    rw [SharedStep.commonRound_eq]
    simp only [SharedStep.program,commonBody,step,bind_assoc,pure_bind]
  · intro s; rfl
  · intro s d x hx
    simp only [step,SharedStep.update]
    split
    · exact hx
    · split <;> exact hx
  · intro s d
    simp only [step,SharedStep.update,native]
    split
    · rfl
    · split <;> rfl

end RCSModel.Soundness.KeccakReplay
end
