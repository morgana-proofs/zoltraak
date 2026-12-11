module

public import RCSModel.Soundness.ProductStep
import LeanVM.Protocol.Compile.SpecRules.Grind

/-! Layer soundness of the native binary/radix-four `productRounds` loop.
The pinned ArkLib tracker progresses its riders on the last layer. -/
@[expose] public section
namespace RCSModel.Soundness.ProductLayer
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front CompPoly CMlPolynomialEval OracleComp OracleSpec
open RCSModel.Standalone
open scoped NNReal ENNReal

variable {I : M3Instance} {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 2 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
  (cands : Word → Set (∀ i, TheOracle I i)) (data : X)

/-- **The walk's doom** with `n` layers left at layer `m`: on the argument's output relation
when none is left; on the layer relation otherwise, where the next step starts. -/
def LayersPre₂ (n m : ℕ) (_h : m + n = μ) (s : GkrState) (hist : List Ev) : Prop :=
  if n = 0 then
    s.point.length = μ ∧ s.values.length = 2 ∧
      HDoom cands (Gkr.relOut 2 μ leaves riders) (layerStmtOf₂ data μ s) hist
  else StepPre₂ (m := m) leaves riders cands data s hist

/-- The lead of the walk with `n` layers left: the next step's combiner, if there is one. -/
noncomputable def nextError₂ (L₀ n : ℕ) : ℝ≥0∞ := if n = 0 then 0 else lambdaError₂ L₀

theorem nextError_le₂ (L₀ n : ℕ) : nextError₂ L₀ n ≤ lambdaError₂ L₀ := by
  unfold nextError₂; split_ifs <;> simp

/-- The doom after a step is the walk's doom with the layers it leaves: the argument's output
relation after the last step, the next layer's relation before. -/
theorem layersPre_of_stepPost₂ (n m : ℕ) (h : m + n = μ) (hn : n ≠ 0) (s : GkrState)
    (hist : List Ev)
    (hp : StepPost₂ leaves riders cands data (trackOf riders n m h) s hist) :
    LayersPre₂ leaves riders cands data (n - ρOf n) (m + ρOf n)
      (by have := ρOf_le hn; omega) s hist := by
  obtain ⟨hl, hv, W, hW, hR⟩ := hp
  unfold LayersPre₂
  split_ifs with h0
  · have hlast : n = ρOf n := by have := ρOf_le hn; omega
    have hm : m + ρOf n = μ := by omega
    unfold trackOf at hR
    rw [dite_eq_left hlast] at hR
    refine ⟨by omega, hv, W, hW, fun o ho hin ↦ hR o ho ?_⟩
    have hvec : Vector.cast hm (vecOf (m + ρOf n) s.point) = vecOf μ s.point := by
      apply Vector.ext
      intro k hk
      simp [vecOf]
    refine (Gkr.stepOutT_progTrack_iff 2 μ leaves riders (ρOf n) m hm _ o).mpr ?_
    simpa only [layerStmtOf₂, hvec] using hin
  · have hlast : ¬ n = ρOf n := by omega
    unfold trackOf at hR
    rw [dite_eq_right hlast] at hR
    exact ⟨hl, hv, W, hW, fun o ho hin ↦ hR o ho
      ((Gkr.stepOutT_constTrack_iff 2 μ leaves riders (ρOf n) m _ o).mpr hin)⟩


theorem rounds_eq_step {n : Nat} (pos : n≠0) (p v : List E) :
    productRounds n p v = (gkrStepCore₂ (ρOf n) ⟨v,p⟩ >>= fun s ↦
      productRounds (n-ρOf n) s.point s.values) := by
  rw [productRounds,dite_eq_right pos]
  by_cases odd : n%2=1 <;> by_cases one : n=1 <;> by_cases two : n=2 <;>
    simp only [gkrStepCore₂,ρOf,beq_iff_eq,odd,one,two,if_true,if_false,bind_assoc,pure_bind,
      List.map_cons,List.map_nil] <;> rfl

open Classical in
noncomputable def roundsSpec {L₀ : Nat} {ε : ENNReal} (fin : ∀ W, (cands W).Finite)
    (card : ∀ W, (cands W).ncard ≤ L₀) (ranges : roundError L₀ 4 ≤ ε)
    (budget : interpLead L₀ 2 (lambdaError₂ L₀) ≤ ε) (n m : Nat) (shape : m+n=μ) (p v : List E) :
    Spec (productRounds n p v) (LayersPre₂ leaves riders cands data n m shape ⟨v,p⟩)
      (fun out ↦ LayersPre₂ leaves riders cands data 0 μ (by simp) ⟨out.2,out.1⟩)
      ε (nextError₂ L₀ n) 0 := by
  by_cases done_ : n=0
  · subst n
    rw [productRounds,dite_eq_left rfl]
    exact (Spec.ret (Post := fun out ↦ LayersPre₂ leaves riders cands data 0 μ (by simp) ⟨out.2,out.1⟩)
      (p,v)).mono (fun _ h ↦ by simpa [LayersPre₂] using h) (fun _ _ h ↦ h) le_rfl
      (by simp [nextError₂]) le_rfl
  · have radix := ρOf_le done_
    have left : (m+ρOf n)+(n-ρOf n)=μ := by omega
    let T := trackOf riders n m shape
    have step := stepSpec₂ leaves riders cands data T (T' := nextError₂ L₀ (n-ρOf n)) fin card
      (by omega) (le_trans (by simpa using roundError_mono L₀ (Nat.pow_le_pow_right (by norm_num)
        (ρOf_le_two n))) ranges) (le_trans (interpLead_mono L₀ (ρOf_le_two n) (nextError_le₂ L₀ _)) budget)
      (⟨v,p⟩ : GkrState)
    rw [rounds_eq_step done_]
    refine (step.bind' fun s ↦ (roundsSpec fin card ranges budget (n-ρOf n) (m+ρOf n) left
      s.point s.values).mono ?_ (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun _ h ↦ by simpa [LayersPre₂,done_] using h) (fun _ _ h ↦ h) le_rfl
      (by simp [nextError₂,done_]) le_rfl
    exact fun hist h ↦ layersPre_of_stepPost₂ leaves riders cands data n m shape done_ s hist h
termination_by n
decreasing_by unfold ρOf; split <;> omega

end RCSModel.Soundness.ProductLayer
end
