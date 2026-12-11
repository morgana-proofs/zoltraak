module

public import RCSModel.Soundness.ChannelValues

/-! The shared interpolation of the two bus children with the gate and endpoint obligations
carried alongside. Successive child-bit and channel challenges cost at most two field roots. -/
@[expose] public section
namespace RCSModel.Soundness.BusSlot

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Soundness.ChannelBatch RCSModel.Soundness.Opening
open Finset
open scoped ENNReal

def childrenFit (s : Standalone.Layout) (w : Nat → UInt64) (beta : E) (g : GateResult) (l t : List E) : Prop :=
  let f := factor s w beta g
  l = [f false 0,f false 1] ∧ t = [f true 0,f true 1]

def beforeChild (s : Standalone.Layout) (w : Nat → UInt64) (beta : E) (g : GateResult) (r : ChannelReads)
    (l t : List E) : Prop :=
  ¬GatesFit s w g r ∨ ¬childrenFit s w beta g l t ∨ ∃ i, endpointError s w g.endpoints i ≠ 0

open Classical in
theorem child_escape (s : Standalone.Layout) (w : Nat → UInt64) (beta : E) (g : GateResult) (r : ChannelReads)
    (l t : List E) (hl : l.length = 2) (ht : t.length = 2) (bad : beforeChild s w beta g r l t) :
    (univ.filter fun x ↦ let o := busChild s beta g r l t x; ¬badReads s w o.1 o.2).card ≤ 1 := by
  classical
  let escapes := fun x ↦ let o := busChild s beta g r l t x; ¬badReads s w o.1 o.2
  have kept (x : E) (esc : escapes x) : GatesFit s w g r ∧
      (multilinearEval l [x] = factor s w beta g false x ∧ multilinearEval t [x] = factor s w beta g true x) ∧
      ¬ ∃ i, endpointError s w g.endpoints i ≠ 0 := by
    dsimp only [escapes] at esc
    rw [badReads_iff,not_or,not_not] at esc
    exact ⟨(gatesFit_child s w beta g r l t x).mp esc.1.1,(portsFit_child s w beta g r l t x).mp esc.1.2,esc.2⟩
  change (univ.filter escapes).card ≤ 1
  rcases bad with gate | children | endpoint
  · have no : ∀ x, ¬escapes x := fun x esc ↦ gate (kept x esc).1
    simp [no]
  · obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
    obtain ⟨c,d,rfl⟩ := List.length_eq_two.mp ht
    by_cases first : [a,b] = [factor s w beta g false 0,factor s w beta g false 1]
    · have wrong := fun right ↦ children ⟨first,right⟩
      apply (card_le_card _).trans (child_roots (factor_line s w beta g true) c d wrong)
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(kept x (mem_filter.mp hx).2).2.1.2⟩
    · apply (card_le_card _).trans (child_roots (factor_line s w beta g false) a b first)
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(kept x (mem_filter.mp hx).2).2.1.1⟩
  · have no : ∀ x, ¬escapes x := fun x esc ↦ (kept x esc).2.2 endpoint
    simp [no]

/-- One fresh scalar for both bus sides. The continuation's leading cost is charged to
the same challenge group, since no new prover value is read before the channel weights. -/
noncomputable def childSpec (s : Standalone.Layout) (w : Nat → UInt64) (beta : E) (g : GateResult)
    (r : ChannelReads) (l t : List E) (hl : l.length = 2) (ht : t.length = 2) (T : ℝ≥0∞) :
    Spec (drawBusChild s beta g r l t) (fun _ ↦ beforeChild s w beta g r l t)
      (fun o _ ↦ badReads s w o.1 o.2) εmsg (1/(Fintype.card E : ℝ≥0∞)+T) T := by
  classical
  let post := fun x (_ : List Ev) ↦
    let o := busChild s beta g r l t x
    badReads s w o.1 o.2
  have sample : Spec VerifierProgram.sampleChallenge (fun _ ↦ beforeChild s w beta g r l t)
      post εmsg (1/(Fintype.card E : ℝ≥0∞)+T) T := by
    refine Spec.sampleE _ (fun _ bad ↦ ?_)
    rw [one_div]
    calc
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * 1 := by
        gcongr
        exact_mod_cast child_escape s w beta g r l t hl ht bad
      _ = _ := mul_one _
  exact sample.bind' fun x ↦
    Spec.ret (Post := fun o _ ↦ badReads s w o.1 o.2) (busChild s beta g r l t x)

end RCSModel.Soundness.BusSlot
end
