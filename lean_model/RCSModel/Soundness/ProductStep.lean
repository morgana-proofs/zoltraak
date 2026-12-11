module

public import LeanVM.Protocol.EndToEnd.Front.BusGkr
public import RCSModel.Soundness.ProductChildren

/-! The two message trees share the same interpolating challenges. Specialize
the pinned LeanVM grand-product proof to their actual arity. No third child
message is read from the proof. -/
@[expose] public section
namespace RCSModel.Soundness.ProductLayer
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front CompPoly CMlPolynomialEval OracleComp OracleSpec
open scoped NNReal ENNReal

def gkrStepCore₂ (step : ℕ) (state : GkrState) : VerifierProgram GkrState := do
  let combiner ← VerifierProgram.sampleChallenge
  let claim := polyEval state.values combiner
  let (x, claim) ← sumcheck claim (2 ^ step + 1) (state.point.map some)
  let child0 ← VerifierProgram.readScalars (2 ^ step)
  let child1 ← VerifierProgram.readScalars (2 ^ step)
  let children := [child0, child1]
  VerifierProgram.require (claim = prodE child0 + combiner * prodE child1)
  let y ← VerifierProgram.sampleChallenges step
  let values := children.map (multilinearEval · y)
  return ⟨values, y ++ x⟩

section Step

variable {I : M3Instance} {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 2 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
  (cands : Word → Set (∀ i, TheOracle I i)) (data : X) {ρ m : ℕ}
  (T : Gkr.RiderTrack μ riders ρ m)

/-- The doom before a step: doom on the layer relation at the wire's state. -/
def StepPre₂ (s : GkrState) (h : List Ev) : Prop :=
  s.point.length = m ∧ s.values.length = 2 ∧
    HDoom cands (Gkr.layerRel 2 μ leaves riders m) (layerStmtOf₂ data m s) h

/-- The doom after a step: doom on the step's output relation at the wire's new state. -/
def StepPost₂ (s : GkrState) (h : List Ev) : Prop :=
  s.point.length = m + ρ ∧ s.values.length = 2 ∧
    HDoom cands (Gkr.stepOutT 2 μ leaves riders ρ m T) (layerStmtOf₂ data (m + ρ) s) h

/-- The layer's family has the wire's equality-mode domains. -/
theorem weights_eq_wireDomain₂ (s : GkrState) (hs : s.point.length = m) (l : E) (k : ℕ)
    (hk : k < (s.point.map some).length) :
    Gkr.weights (F := E) (X := X) 2 m (layerStmtOf₂ data m s, l) (0 + k) =
      wireDomain (s.point.map some)[k] := by
  have hk' : k < m := by simpa [hs] using hk
  simp only [Gkr.weights, SumcheckRound.normalizedWeights, zero_add, hk', ↓reduceDIte,
    wireDomain, List.getElem_map, layerStmtOf₂, vecOf, Vector.getElem_ofFn]
  simp [List.getD_eq_getElem?_getD, show k < s.point.length by omega]

/-- **The descendants keep doom**: values that pass the check carry doom on the sumcheck's last
stage to doom on `childRelT … 0`. -/
theorem children_keep₂ {C : Set (∀ i, TheOracle I i)}
    {st : SumcheckRound.Stmt (Gkr.LayerX X E 2 m) E m}
    (hpre : RelDoom C (SumcheckRound.rel (Gkr.familyT 2 μ leaves riders ρ m T) m) st)
    (ch : Fin 2 → CMlPolynomialEval E ρ) (hc : Gkr.combineCheck 2 ρ m st ch = true) :
    RelDoom C (Gkr.childRelT 2 μ leaves riders ρ m T 0) (Gkr.childNext 2 ρ m st ch) :=
  say_keep (Gkr.childrenSecurity 2 μ leaves riders ρ m T) hpre ch hc

/-- The wire's check of the descendants is the protocol's. -/
theorem combineCheck_eq₂ (st : SumcheckRound.Stmt (Gkr.LayerX X E 2 m) E m)
    (children : List (List E)) (hc : children.length = 2)
    (hch : ∀ t ∈ children, t.length = 2 ^ ρ)
    (heq : st.2.2 = polyEval (children.map prodE) st.1.2) :
    Gkr.combineCheck 2 ρ m st (childrenOf₂ ρ children) = true := by
  rw [Gkr.combineCheck, decide_eq_true_eq, heq,
    polyEval_eq_powerBatch₂ _ (by simp [hc])]
  congr 1
  funext t
  have ht : (t : ℕ) < children.length := by rw [hc]; exact t.isLt
  show (children.map prodE).getD t 0 = ∏ c : Fin (2 ^ ρ), (vecOf (2 ^ ρ) (children.getD t []))[c]
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, prodE_eq_prod,
    List.getD_eq_getElem _ _ ht, prod_eq_prod_vecOf _ (hch _ (List.getElem_mem ht))]

/-- The error of a combiner over at most `L₀` candidates: `L₀ / |E|` (two trees). -/
noncomputable def lambdaError₂ (L₀ : ℕ) : ℝ≥0∞ :=
  L₀ * ((((2 - 1 : ℕ) : ℝ≥0) / (Nat.card E : ℝ≥0) : ℝ≥0) : ℝ≥0∞)

/-- The doom after the combiner that starts a step at radix `2 ^ ρ'` from layer `m'`. -/
def LambdaDoom₂ {ρ' m' : ℕ} (T' : Gkr.RiderTrack μ riders ρ' m') (W : Word)
    (ls : Gkr.LayerStmt X E 2 m') (c : E) : Prop :=
  RelDoom (cands W) (SumcheckRound.rel (Gkr.familyT 2 μ leaves riders ρ' m' T') 0)
    (Gkr.lambdaNext 2 m' ls c)

open Classical in
/-- **A combiner escapes** doom on the layer relation with probability at most `L₀ / |E|`. -/
theorem lambda_escape₂ {ρ' m' : ℕ} (T' : Gkr.RiderTrack μ riders ρ' m') (hm : m' + ρ' ≤ μ)
    {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) (W : Word)
    (ls : Gkr.LayerStmt X E 2 m')
    (hR : RelDoom (cands W) (Gkr.layerRel 2 μ leaves riders m') ls) :
    (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c ↦
      ¬ LambdaDoom₂ leaves riders cands T' W ls c).card : ℝ≥0∞) ≤ lambdaError₂ L₀ :=
  draw_escape_le (Gkr.lambdaSecurity 2 μ leaves riders ρ' m' id T' hm
      (relS := Gkr.layerRel 2 μ leaves riders m') fun _ _ ↦ Iff.rfl) (hfin W) (hcard W) hR rfl

variable {εmax T' : ℝ≥0∞}

open Classical in
/-- **A layer step** of the wire's GKR walk at radix `2 ^ ρ` from layer `m`: from doom on the
layer relation to doom on the step's output relation. The combiner, drawn first, is charged
`L₀ / |E|` (`lambda_escape₂`), each sumcheck round's challenge `L₀ · 2^ρ / |E|`, each
combination challenge `L₀ / |E|`. -/
noncomputable def stepSpec₂ {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hm : m + ρ ≤ μ)
    (he : roundError L₀ (2 ^ ρ) + 0 ≤ εmax) (hT : interpLead L₀ ρ T' ≤ εmax)
    (s : GkrState) :
    Spec (gkrStepCore₂ ρ s) (StepPre₂ (m := m) leaves riders cands data s)
      (StepPost₂ leaves riders cands data T) εmax (lambdaError₂ L₀ + 0) T' :=
  if hs : s.point.length = m ∧ s.values.length = 2 then
    (Spec.sampleE (lambdaError₂ L₀) (Post := fun c h ↦ HDoom cands
        (SumcheckRound.rel (Gkr.familyT 2 μ leaves riders ρ m T) 0)
        (Gkr.lambdaNext 2 m (layerStmtOf₂ data m s) c) h)
      (fun h₀ hp ↦ by
        obtain ⟨-, -, W, hW, hR⟩ := hp
        refine le_trans ?_ (lambda_escape₂ leaves riders cands T hm hfin hcard W _ hR)
        gcongr with c _
        intro hD
        exact ⟨W, firstWord_append hW _, hD⟩)).bind' fun combiner ↦
    ((wireSumcheckSpec (T := 0) (Gkr.familyT 2 μ leaves riders ρ m T) cands
      (Gkr.familyT_consistent 2 μ leaves riders ρ m T) (Gkr.familyT_sound 2 μ leaves riders ρ m T)
      hfin hcard Nat.one_le_two_pow he (layerStmtOf₂ data m s, combiner) (s.point.map some) 0
      #v[] (polyEval s.values combiner) (by simp [hs.1])
      (weights_eq_wireDomain₂ data s hs.1 _)).mono
      (fun h hp ↦ by rw [polyEval_eq_powerBatch₂ _ hs.2]; exact hp) (fun _ _ h ↦ h) le_rfl
      (sumcheckLead_le _ _) le_rfl).bind' fun ⟨x, claim⟩ ↦
    let P0 := SumcheckPost (Gkr.familyT 2 μ leaves riders ρ m T) cands
      (layerStmtOf₂ data m s, combiner) m #v[] (x, claim)
    have hP0 : ∀ h z, P0 h → P0 (h ++ [Ev.read z]) := fun _ _ hp ↦ ⟨hp.1, hp.2.append _⟩
    have hread : VerifierProgram.readScalars (2 ^ ρ - 1 + 1) = VerifierProgram.readScalars (2 ^
        ρ) := by
      rw [Nat.sub_add_cancel Nat.one_le_two_pow]
    (Spec.congr hread (readNSuccSpec P0 hP0 zero_le (2 ^ ρ - 1))).bind' fun child0 ↦
    let P1 := fun h ↦ child0.length = 2 ^ ρ - 1 + 1 ∧ P0 h
    (Spec.congr hread (readNSuccSpec P1 (fun _ _ hp ↦ ⟨hp.1, hP0 _ _ hp.2⟩) hT
      (2 ^ ρ - 1))).bind' fun child1 ↦
    if hq : x.length = m ∧ child0.length = 2 ^ ρ ∧ child1.length = 2 ^ ρ then
      let base : X × (Vector E m × (Fin 2 → CMlPolynomialEval E ρ)) :=
        (data, (vecOf m x, childrenOf₂ ρ [child0, child1]))
      have hch : ∀ t ∈ [child0, child1], t.length = 2 ^ ρ := by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        exacts [hq.2.1, hq.2.2]
      (Spec.require (Post := fun _ h ↦
          HDoom cands (Gkr.childRelT 2 μ leaves riders ρ m T 0) (base, #v[]) h)
        (fun _ hp hc ↦ by
          obtain ⟨-, -, -, W, hW, hR⟩ := hp
          exact ⟨W, hW, children_keep₂ leaves riders T hR _ (combineCheck_eq₂ _ _ rfl hch (by simpa [polyEval,mul_comm,add_comm] using hc))⟩)).bind'
        fun _ ↦
      (interpSpec₂ leaves riders cands T (T' := T') hfin hcard base ρ 0 #v[]).bind' fun y ↦
      if hy : y.length = ρ then
        (Spec.ret (Post := StepPost₂ leaves riders cands data T)
          ⟨[child0, child1].map (multilinearEval · y), y ++ x⟩).mono
          (fun _ hp ↦ by
            obtain ⟨-, W, hW, hR⟩ := hp
            have hR' : RelDoom (cands W) (Gkr.childRelT 2 μ leaves riders ρ m T ρ)
                (base, vecOf ρ y) := by
              have key : ∀ k, k = ρ → RelDoom (cands W) (Gkr.childRelT 2 μ leaves riders ρ m T k)
                  (base, vecOf k y) →
                  RelDoom (cands W) (Gkr.childRelT 2 μ leaves riders ρ m T ρ)
                    (base, vecOf ρ y) := by
                rintro k rfl h
                exact h
              exact key (0 + ρ) (Nat.zero_add ρ) hR
            have hR'' : RelDoom (cands W) (Gkr.stepOutT 2 μ leaves riders ρ m T)
                (Gkr.interpDone 2 ρ m (base, vecOf ρ y)) := fun o ho hin ↦
              hR' o ho ((Gkr.interpDone_mem_stepOutT_iff 2 μ leaves riders ρ m T _ o).mp hin)
            rw [interpDone_eq₂ data x y [child0, child1] hy rfl hch] at hR''
            exact ⟨by simp [hy, hq.1]; omega, by simp, W, hW, hR''⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else specOfFalse fun _ hp ↦ hy hp.1
    else specOfFalse fun _ hp ↦ hq ⟨by have := hp.2.2.1; simpa using this,
      by have := Nat.one_le_two_pow (n := ρ); have := hp.2.1; omega,
      by have := Nat.one_le_two_pow (n := ρ); have := hp.1; omega⟩
  else specOfFalse fun _ hp ↦ hs ⟨hp.1, hp.2.1⟩

end Step

end RCSModel.Soundness.ProductLayer
end
