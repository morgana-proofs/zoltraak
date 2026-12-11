module

public import RCSModel.Soundness.PackedRing
public import LeanVM.Protocol.Whir.Params.Iface
import LeanVM.Protocol.Compile.SpecRules.Leaves

/-! The two-claim WHIR call in the tiled verifier, with its deployed ladder and list-size
bound. The conclusion selects a single candidate for both claims on the first commitment. -/

@[expose] public section
namespace RCSModel.Soundness.Opening

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.VerifierProgramLogic
open scoped ENNReal

theorem admissible {s : Standalone.Layout} (valid : s.valid = true) :
    Whir.Admissible s.stack s.statement.logInvRate.toNat := by
  by_contra outside
  simp [Standalone.Layout.valid,Whir.ladder,outside] at valid

/-- A common candidate of the level-zero commitment at the deployed proximity threshold. -/
def commonCandidate (μ rate : Nat) (claims : List StackClaim) (h : List Ev) : Prop :=
  ∃ q ∈ Candidates μ rate (thr0Of μ rate) (wordOf (commits h) 0),
    ∀ c ∈ claims, StackClaim.Holds μ c q

open Classical in
/-- The executable WHIR call produces a candidate satisfying any property implied by its
two openings. Its first commitment and the arguments of both claims are fixed before batching. -/
noncomputable def candidateSpec {μ rate : Nat} (adm : Whir.Admissible μ rate)
    (a b : StackClaim) (ha : IsMultiaffine μ a.1) (hb : IsMultiaffine μ b.1)
    (Good : Column μ → Prop) :
    Spec (verifyStackedOpening μ rate [a,b])
      (fun h ↦ ShapeOK₀ μ rate (commits h) ∧
        ∀ q ∈ Candidates μ rate (thr0Of μ rate) (wordOf (commits h) 0),
          StackClaim.Holds μ a q → StackClaim.Holds μ b q → Good q)
      (fun _ h ↦ ∃ q ∈ Candidates μ rate (thr0Of μ rate) (wordOf (commits h) 0), Good q)
      εmsg ((listMax₀ μ rate : ℝ≥0∞) / Fintype.card E) 0 := by
  let cs := [a,b]
  have multi : ∀ c ∈ cs, IsMultiaffine μ c.1 := by
    intro c hc
    simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb
  let result := fun (_ : Unit) (h : List Ev) ↦
    ∃ q ∈ Candidates μ rate (thr0Of μ rate) (wordOf (commits h) 0), Good q
  have raw := deployedStackedSpec adm cs multi (fun q ↦ ¬ Good q)
  rw [← verifyStackedOpeningG_unit]
  refine (raw.mono (Post' := fun _ ↦ result ()) ?_ ?_ le_rfl ?_ le_rfl).bind
    (fun _ ↦ Spec.ret (Post := result) ())
  · rintro h ⟨shape,hgood⟩
    refine ⟨shape,fun q hq bad ↦ ?_⟩
    by_contra! all
    exact bad (hgood q hq (all a List.mem_cons_self) (all b (by simp [cs])))
  · intro tr h good
    obtain ⟨q,hq,hgood⟩ := traceGood_cands adm _ tr (commits h) good
    exact ⟨q,hq,Classical.not_not.mp hgood⟩
  · simp [eBatch,cs]

/-- A single candidate satisfies both the ring-switch and OOD claims. -/
noncomputable def twoClaimSpec {μ rate : Nat} (adm : Whir.Admissible μ rate)
    (a b : StackClaim) (ha : IsMultiaffine μ a.1) (hb : IsMultiaffine μ b.1) :
    Spec (verifyStackedOpening μ rate [a,b]) (fun h ↦ ShapeOK₀ μ rate (commits h))
      (fun _ ↦ commonCandidate μ rate [a,b]) εmsg
      ((listMax₀ μ rate : ℝ≥0∞) / Fintype.card E) 0 :=
  (candidateSpec adm a b ha hb (fun q ↦ ∀ c ∈ [a,b], StackClaim.Holds μ c q)).mono
    (fun _ shape ↦ ⟨shape, fun q _ h₁ h₂ c hc ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl
      · exact h₁
      · exact h₂⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

abbrev Closing.ringClaim {s r value ends ood} (c : Closing s r value ends ood) : StackClaim :=
  let words := c.point.drop 6
  let mapped := mapResult words c.slices c.draws
  paddedClaim words mapped.1 mapped.2

theorem Closing.words_fit {s r value ends ood} (c : Closing s r value ends ood) :
    (c.point.drop 6).length ≤ s.stack := by
  simp only [List.length_drop,c.point_length,Nat.add_sub_cancel,Standalone.Layout.stack]
  exact le_max_right _ _

/-- Specialization to the very claims obtained by reading the tiled proof, including its
earlier OOD sample. No assumptions about the prover's slice values or challenges are needed. -/
noncomputable def Closing.whirSpec {s r value ends ood} (c : Closing s r value ends ood)
    (valid : s.valid = true) (early : PossibleReturn (readOod s.stack) ood) :
    Spec (verifyStackedOpening s.stack s.statement.logInvRate.toNat [c.ringClaim,ood])
      (fun h ↦ ShapeOK₀ s.stack s.statement.logInvRate.toNat (commits h))
      (fun _ ↦ commonCandidate s.stack s.statement.logInvRate.toNat [c.ringClaim,ood])
      εmsg ((listMax₀ s.stack s.statement.logInvRate.toNat : ℝ≥0∞) / Fintype.card E) 0 := by
  apply twoClaimSpec (admissible valid)
  · exact isMultiaffine_of_multilinear (padded_multilinear _ _ _ _)
  · obtain ⟨z,hz,hw⟩ := ood_point early
    rw [hw,← hz]
    exact isMultiaffine_eqEval z

end RCSModel.Soundness.Opening
end
