module

public import RCSModel.Soundness.StackedOpening
import LeanVM.Protocol.EndToEnd.Sound.Moves
import LeanVM.Protocol.EndToEnd.Sound.Frame

/-! Composition of the tiled verifier's last two subprotocols. The ring map and WHIR's
batching challenge share one grind. The input to the composition can be any list of 64
scalars chosen after the prover has seen the word point and the earlier OOD opening. -/

@[expose] public section
namespace RCSModel.Soundness.Opening

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open scoped ENNReal

/-- The interactive specification's event history yields a path through the same byte-program
instructions. This allows structural facts about accepted byte proofs to be reused in a Spec. -/
theorem possible_after_ret {α : Type} (p : VerifierProgram α) (events : List Ev) (a : α)
    (seen : p.after events = some (.ret a)) : VerifierProgramLogic.PossibleReturn p a := by
  induction events generalizing p with
  | nil =>
    rw [VerifierProgram.after] at seen
    obtain rfl := Option.some.inj seen
    exact .ret a
  | cons e es ih =>
    cases p <;> cases e <;> simp only [VerifierProgram.after,reduceCtorEq] at seen
    all_goals try (split at seen <;> try contradiction)
    all_goals first
      | exact .read _ (ih _ seen)
      | exact .sample _ (ih _ seen)
      | exact .grind _ (ih _ seen)
      | exact .commit _ _ _ (ih _ seen)
      | exact .query _ _ _ (ih _ seen)

theorem ring_multilinear (μ : Nat) (pt slices : List E) :
    ∀ l r, (ringSwitch pt slices).after l = some (.ret r) →
      IsMultiaffine μ (paddedClaim pt r.1 r.2).1 := by
  intro l r h
  obtain ⟨_,_,rfl⟩ := ring_draws (possible_after_ret _ _ _ h)
  exact isMultiaffine_of_multilinear (padded_multilinear _ _ _ _)

theorem ring_budget {μ rate : Nat} (adm : Whir.Admissible μ rate) :
    let L := listMax₀ μ rate
    (L : ℝ≥0∞) * (2 / Fintype.card E) < 1 ∧
      (2 : ℝ≥0∞)⁻¹ ^ Whir.batchGrindingBits *
        (L * (2 / Fintype.card E) + L / Fintype.card E) ≤ εmsg := by
  let L := listMax₀ μ rate
  have bound : (maxStackedClaims + 1) * L ≤ 2 ^ (Whir.batchGrindingBits + 3) := by
    rw [← countBits_eq]
    exact lambda_row adm
  change (L : ℝ≥0∞) * (2 / Fintype.card E) < 1 ∧ _
  have two : (L : ℝ≥0∞) * (2 / Fintype.card E) = ((L*2 : Nat) : ℝ≥0∞) / Fintype.card E := by
    rw [← mul_div_assoc,Nat.cast_mul,Nat.cast_ofNat]
  change _ ∧ (2 : ℝ≥0∞)⁻¹^Whir.batchGrindingBits *
    (L * (2 / Fintype.card E) + L / Fintype.card E) ≤ εmsg
  rw [two,ENNReal.div_add_div_same,← Nat.cast_add]
  norm_num [maxStackedClaims,Whir.batchGrindingBits] at bound
  exact ⟨div_card_lt_one (by omega), discount_le _ _ (by norm_num [Whir.batchGrindingBits]; omega)⟩

/-- The tail's successful postcondition identifies one candidate of the committed codeword.
Every announced slice is the multilinear evaluation of that candidate's bit slice. -/
def matchesSlices {μ : Nat} (pt : List E) (sv : Fin 64 → E) (ood : StackClaim)
    (q : Column μ) : Prop :=
  packedSlice q pt = sv ∧ StackClaim.Holds μ ood q

open Classical in
/-- The lead and follower terms are zero after composing the two phases. Both the map and the
WHIR challenge are charged to the same thirteen-bit grind, for every admissible stack and rate. -/
noncomputable def ringAndWhirSpec {μ rate : Nat} (adm : Whir.Admissible μ rate) (W : Word)
    (pt : List E) (fit : pt.length ≤ μ) (sv : Fin 64 → E) (ood : StackClaim)
    (multi : IsMultiaffine μ ood.1) :
    Spec (Standalone.ringAndWhir μ rate pt (List.ofFn sv) ood)
      (fun h ↦ ShapeOK₀ μ rate (commits h) ∧ wordOf (commits h) 0 = W)
      (fun _ h ↦ ∃ q ∈ Candidates μ rate (thr0Of μ rate) (wordOf (commits h) 0),
        matchesSlices pt sv ood q) εmsg 0 0 := by
  let S := Candidates μ rate (thr0Of μ rate) W
  let G := fun q : Column μ ↦ packedSlice q pt ≠ sv
  let RC := fun (r : E × (List E → E)) (q : Column μ) ↦ StackClaim.Holds μ (paddedClaim pt r.1 r.2) q
  let L := listMax₀ μ rate
  let fixed := fun cs ↦ ShapeOK₀ μ rate cs ∧ wordOf cs 0 = W
  have soundMap : RingClaimBad (fun q : Column μ ↦ packedSlice q pt) sv RC pt := by
    intro q ch hn ok
    apply (holds_iff_ringBad q pt (List.ofFn sv) ch fit hn).1
    simpa only [RC,Front.ringResult,mapResult,ringMapWidth,Ring.verifier_ringTarget,Ring.verifier_ringCoefficients] using ok
  have h := candidates_facts adm W
  have budgets := ring_budget adm
  let ringSpec' := ringSpec S G (fun q : Column μ ↦ packedSlice q pt) sv RC soundMap h.1 h.2
    budgets.1 budgets.2
  have phase := EndToEnd.Sound.Spec.frame
    (EndToEnd.Sound.Spec.retInv ringSpec' _ (ring_multilinear μ pt (List.ofFn sv)))
    (fun h ↦ fixed (commits h))
    (keep_commits (moves_ringSwitch pt (List.ofFn sv)) fixed)
  refine (phase.mono (fun h root ↦ ⟨fun q _ falseSlices ↦ falseSlices.1 falseSlices.2,root⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' ?_
  rintro ⟨v,w⟩
  let r : E × (List E → E) := (v,w)
  by_cases valid : IsMultiaffine μ (paddedClaim pt r.1 r.2).1
  · refine (candidateSpec adm (paddedClaim pt r.1 r.2) ood valid multi (matchesSlices pt sv ood)).mono
      ?_ (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    rintro h ⟨⟨post,_⟩,shape,hw⟩
    refine ⟨shape,fun q hq ringH oodH ↦ ⟨?_,oodH⟩⟩
    by_contra diff
    rw [hw] at hq
    exact post q hq ⟨diff,ringH⟩
  · exact Compile.Spec.dead.mono (fun _ pre ↦ valid pre.1.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end RCSModel.Soundness.Opening
end
