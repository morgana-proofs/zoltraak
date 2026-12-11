module

public import LeanVM.Protocol.EndToEnd.Front.BusGkr
public import RCSModel.Soundness.ProductLayer

/-! The two message trees share the same interpolating challenges. Specialize
the pinned LeanVM grand-product proof to their actual arity. No third child
message is read from the proof. -/
@[expose] public section
namespace RCSModel.Soundness.ProductLayer
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front CompPoly CMlPolynomialEval OracleComp OracleSpec
open scoped NNReal ENNReal

def valuesFn₂ (vals : List E) : Fin 2 → E := fun t ↦ vals.getD t 0

/-- Horner on the two values at the combiner is the protocol's batch by powers. -/
theorem polyEval_eq_powerBatch₂ (vals : List E) (hlen : vals.length = 2) (l : E) :
    polyEval vals l = powerBatch (valuesFn₂ vals) l := by
  rw [polyEval_eq_sum_range, hlen, powerBatch, ← Fin.sum_univ_eq_sum_range]
  rfl

section State

variable {X : Type} (data : X)

/-- The protocol's layer statement of the wire's GKR state: the public data, the point, the two
values. -/
def layerStmtOf₂ (m : ℕ) (s : GkrState) : Gkr.LayerStmt X E 2 m :=
  (data, (vecOf m s.point, valuesFn₂ s.values))

/-- The descendants' message of the wire's two lists. -/
def childrenOf₂ (ρ : ℕ) (children : List (List E)) : Fin 2 → CMlPolynomialEval E ρ :=
  fun t ↦ vecOf (2 ^ ρ) (children.getD t [])

/-- **The wire's step output is the protocol's interpolated statement**: the point `y ++ x`, and
each tree's `multilinear_eval` of its descendants at `y`. -/
theorem interpDone_eq₂ {ρ m : ℕ} (x y : List E) (children : List (List E))
    (hy : y.length = ρ) (hc : children.length = 2)
    (hch : ∀ t ∈ children, t.length = 2 ^ ρ) :
    Gkr.interpDone 2 ρ m (((data, (vecOf m x, childrenOf₂ ρ children)), vecOf ρ y)) =
      layerStmtOf₂ data (m + ρ) ⟨children.map (multilinearEval · y), y ++ x⟩ := by
  refine Prod.ext rfl (Prod.ext (vecOf_append y x hy).symm (funext fun t ↦ ?_))
  show evalMle (childrenOf₂ ρ children t) (vecOf ρ y) =
    (children.map (multilinearEval · y)).getD t 0
  have ht : (t : ℕ) < children.length := by rw [hc]; exact t.isLt
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, childrenOf₂,
    List.getD_eq_getElem _ _ ht, ← multilinearEval_eq_evalMle,
    toList_vecOf _ (hch _ (List.getElem_mem ht)), toList_vecOf _ hy]

end State

section Interp

variable {I : M3Instance} {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 2 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
  (cands : Word → Set (∀ i, TheOracle I i)) {ρ m : ℕ} (T : Gkr.RiderTrack μ riders ρ m)

open Classical in
/-- A combination challenge escapes doom on `childRelT` with probability at most `L₀ / |E|`. -/
theorem interp_escape_le₂ {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) {i : ℕ} (s : Gkr.InterpStmt X E 2 m ρ i) (h₀ : List Ev)
    (hpre : HDoom cands (Gkr.childRelT 2 μ leaves riders ρ m T i) s h₀) :
    (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c ↦ ¬ HDoom cands
        (Gkr.childRelT 2 μ leaves riders ρ m T (i + 1)) (s.1, s.2.push c)
        (h₀ ++ [Ev.sample c])).card : ℝ≥0∞) ≤ unitError L₀ := by
  obtain ⟨W, hW, hR⟩ := hpre
  have hsub : (Finset.univ.filter fun c ↦ ¬ HDoom cands
        (Gkr.childRelT 2 μ leaves riders ρ m T (i + 1)) (s.1, s.2.push c)
        (h₀ ++ [Ev.sample c])) ⊆ Finset.univ.filter fun c ↦ ∃ o ∈ cands W,
          ((Gkr.interpNext 2 ρ m s c, o), ()) ∈ Gkr.childRelT 2 μ leaves riders ρ m T (i + 1) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    by_contra hno
    exact hc ⟨W, firstWord_append hW _, fun o ho hin ↦ hno ⟨o, ho, hin⟩⟩
  refine le_trans (by gcongr) (card_exists_le (e := (Fintype.card E : ℝ≥0∞)⁻¹) (hfin W)
    (hcard W) _ fun o ho ↦ ?_)
  have h1 := Gkr.card_interpNext_le 2 μ leaves riders ρ m T s o (hR o ho)
  rw [natCard_subtype_eq_card_filter] at h1
  calc (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c ↦
        ((Gkr.interpNext 2 ρ m s c, o), ()) ∈ Gkr.childRelT 2 μ leaves riders ρ m T (i + 1)).card :
          ℝ≥0∞)
      ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * 1 := by
        gcongr
        exact_mod_cast (le_of_eq (by congr)).trans h1
    _ = (Fintype.card E : ℝ≥0∞)⁻¹ := mul_one _

variable {εmax T' : ℝ≥0∞}

/-- **The combination challenges** (`samples(step)` after the descendants): from doom on
`childRelT … i` at the challenges `pre` so far, to doom on `childRelT … (i + n)`, each challenge
charged `L₀ / |E|`. -/
noncomputable def interpSpec₂ {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀)
    (base : X × (Vector E m × (Fin 2 → CMlPolynomialEval E ρ))) :
    (n i : ℕ) → (pre : Vector E i) →
      Spec (VerifierProgram.sampleChallenges n) (HDoom cands (Gkr.childRelT 2 μ leaves riders ρ m T i) (base, pre))
        (fun ys h ↦ ys.length = n ∧ HDoom cands (Gkr.childRelT 2 μ leaves riders ρ m T (i + n))
          (base, vecOf (i + n) (pre.toList ++ ys)) h) εmax (interpLead L₀ n T') T'
  | 0, i, pre => (Spec.ret (Post := fun ys h ↦ ys.length = 0 ∧ HDoom cands
      (Gkr.childRelT 2 μ leaves riders ρ m T (i + 0)) (base, vecOf (i + 0) (pre.toList ++ ys)) h)
      []).mono (fun h hp ↦ ⟨rfl, by simpa [vecOf_toList] using hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  | n + 1, i, pre =>
    (Spec.sampleE (unitError L₀) (Post := fun c h ↦ HDoom cands
      (Gkr.childRelT 2 μ leaves riders ρ m T (i + 1)) (base, pre.push c) h)
      fun h₀ hp ↦ interp_escape_le₂ leaves riders cands T hfin hcard (base, pre) h₀ hp).bind'
      fun c ↦ (interpSpec₂ hfin hcard base n (i + 1) (pre.push c)).bind' fun ys ↦
        (Spec.ret (Post := fun ys h ↦ ys.length = n + 1 ∧ HDoom cands
          (Gkr.childRelT 2 μ leaves riders ρ m T (i + (n + 1)))
          (base, vecOf (i + (n + 1)) (pre.toList ++ ys)) h) (c :: ys)).mono
          (fun h hp ↦ ⟨by simp [hp.1], by
            have h2 := hp.2
            rw [show i + 1 + n = i + (n + 1) by omega, Vector.toList_push,
              List.append_assoc] at h2
            exact h2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Interp

end RCSModel.Soundness.ProductLayer
end
