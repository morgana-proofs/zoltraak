module

public import RCSModel.Soundness.EndpointBatch

/-! Soundness certificate for the complete executable tiling phase, including the
endpoint coefficients and the case where no candidate answers the early OOD opening. -/

@[expose] public section
namespace RCSModel.Soundness.Opening

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone (LocalPoint)
open scoped ENNReal

theorem moves_endpoints (ends : List (LocalPoint × E)) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (endpointSamples ends) := by
  rw [endpoint_program]
  exact Moves.seq' (Moves.sampleN _) fun _ _ ↦ trivial

/-- If every candidate compatible with the root and OOD value disagrees with at least
one claimed virtual read, the tiling verifier rejects on the certificate's good histories.
The OOD stage provides `unique` even when no compatible candidate exists. All endpoint
coefficients together contribute one inverse-field-size leading error. -/
noncomputable def openTiledSpec {s : Standalone.Layout} (valid : s.valid = true)
    (W : Word) (r : LocalPoint) (value : E) (ends : List (LocalPoint × E)) (ood : StackClaim)
    (unique : (answering s.stack s.statement.logInvRate.toNat W ood).Subsingleton)
    (multi : IsMultiaffine s.stack ood.1) :
    Spec (Standalone.openTiled s r value ends ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
        ∀ q ∈ answering s.stack s.statement.logInvRate.toNat W ood,
          wrongRead s (candidateWords q) r value ends)
      (fun _ _ ↦ False) εmsg (1/(Fintype.card E : ℝ≥0∞)) 0 := by
  classical
  let rate := s.statement.logInvRate.toNat
  let candidates := answering s.stack rate W ood
  let root := rootShape s.stack rate W
  let q : Column s.stack := if h : candidates.Nonempty then h.choose else ⟨Vector.replicate _ 0⟩
  have selected (h : candidates.Nonempty) : q ∈ candidates := by simpa only [q,dite_eq_left h] using h.choose_spec
  have sole : ∀ x ∈ candidates, x = q := fun x hx ↦ unique hx (selected ⟨x,hx⟩)
  let bad := ∀ x ∈ candidates, wrongRead s (candidateWords x) r value ends
  let miss := fun e ↦ candidates.Nonempty → target value e ≠
    Accumulator.Cube.sum (s.header.wordBits.toNat+6) (summand s r e (candidateWords q))
  have samples : Spec (endpointSamples ends) (fun _ ↦ bad) (fun e _ ↦ miss e)
      εmsg (1/(Fintype.card E : ℝ≥0∞)) 0 := by
    by_cases h : candidates.Nonempty
    · exact (endpointsSpec s (candidateWords q) r value ends).mono
        (fun _ all ↦ all q (selected h)) (fun _ _ wrong _ ↦ wrong) le_rfl le_rfl le_rfl
    · exact (returnsSpec _).mono (fun _ _ ↦ trivial) (fun _ _ _ yes ↦ (h yes).elim)
        le_rfl zero_le le_rfl
  have saved := EndToEnd.Sound.Spec.frame samples root
    (keep_commits (moves_endpoints ends) (fun cs ↦ ShapeOK₀ s.stack rate cs ∧ wordOf cs 0 = W))
  unfold Standalone.openTiled
  refine (saved.mono (Post' := fun e h ↦ root h ∧ miss e) (fun _ pre ↦ ⟨pre.2, pre.1⟩) (fun _ _ post ↦ ⟨post.2,post.1⟩)
    le_rfl le_rfl le_rfl).bind' ?_
  intro e
  let P := fun h ↦ root h ∧ miss e
  have first : Spec (VerifierProgram.require (!s.header.tiles.isEmpty ∨ value = 0))
      P (fun _ ↦ P) εmsg 0 0 := Spec.require fun _ hp _ ↦ hp
  have second : Spec (VerifierProgram.require (s.header.tiles.any (·.view == .bit) ∨
      e.all (fun (_,v,_) ↦ v == 0))) P (fun _ ↦ P) εmsg 0 0 :=
    Spec.require fun _ hp _ ↦ hp
  exact first.bind' fun _ ↦ second.bind' fun _ ↦ weightedSpec valid W r value e ood multi q sole

end RCSModel.Soundness.Opening
end
