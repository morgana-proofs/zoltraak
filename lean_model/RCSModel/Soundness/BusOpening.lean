module

public import RCSModel.Soundness.BusChildSpec

/-! Full commitment suffix beginning with the common child-bit challenge for the last bus
product. The following channel challenges are in the same prover-message-free group. -/
@[expose] public section
namespace RCSModel.Soundness.BusSlot

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Soundness.ChannelBatch RCSModel.Soundness.Opening
open Finset
open scoped ENNReal

noncomputable def busOpeningSpec {s : Standalone.Layout} (valid : s.valid = true) (keyOk : s.key.admissible = true)
    (W : Word) (beta : E) (g : GateResult) (r : ChannelReads) (width : WellSized r)
    (l t : List E) (hl : l.length = 2) (ht : t.length = 2) (ood : StackClaim)
    (unique : (answering s.stack s.statement.logInvRate.toNat W ood).Subsingleton)
    (multi : IsMultiaffine s.stack ood.1) :
    Spec (batchBusChild s beta g r l t >>= fun out ↦ openGateWitness s out ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
        ∀ q ∈ answering s.stack s.statement.logInvRate.toNat W ood, beforeChild s (candidateWords q) beta g r l t)
      (fun tensor _ ↦ s.key.freshValue tensor ≠ tensor.value) εmsg (KeccakGkr.errE 2) 0 := by
  classical
  let S := answering s.stack s.statement.logInvRate.toNat W ood
  let root := rootShape s.stack s.statement.logInvRate.toNat W
  let cost := 1/(Fintype.card E : ℝ≥0∞)
  let post := fun (x : E) h ↦ root h ∧ ∀ q ∈ S, let o := busChild s beta g r l t x
    badReads s (candidateWords q) o.1 o.2
  let pre := fun h ↦ root h ∧ ∀ q ∈ S, beforeChild s (candidateWords q) beta g r l t
  have sample : Spec VerifierProgram.sampleChallenge pre post εmsg (cost+cost) cost := by
    refine Spec.sampleE cost ?_
    intro h hp
    have root' (x : E) : root (h++[Ev.sample x]) := by
      simpa only [root,rootShape,commits_sample] using hp.1
    have cardinal : (univ.filter fun x ↦ ¬post x (h++[Ev.sample x])).card ≤ 1 := by
      by_cases live : S.Nonempty
      · let q := live.choose
        have inside : q ∈ S := live.choose_spec
        apply (card_le_card _).trans (child_escape s (candidateWords q) beta g r l t hl ht (hp.2 q inside))
        intro x hx
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        dsimp only
        intro ok
        apply (mem_filter.mp hx).2
        exact ⟨root' x,fun q' hq ↦ (unique inside hq) ▸ ok⟩
      · have always (x : E) : post x (h++[Ev.sample x]) := ⟨root' x,fun q hq ↦ (live ⟨q,hq⟩).elim⟩
        simp [always]
    change _ ≤ 1/(Fintype.card E : ℝ≥0∞)
    rw [one_div]
    calc
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * 1 := by
        gcongr
        norm_cast
        convert cardinal using 2
        ext x
        simp
      _ = _ := mul_one _
  have priced : cost+cost = KeccakGkr.errE 2 := by simp [cost,KeccakGkr.errE,two_mul]
  rw [← priced]
  let out := fun x ↦ busChild s beta g r l t x
  have next (x : E) := batchOpeningSpec valid keyOk W (out x).1 (out x).2
    (show WellSized (out x).2 from width) ood unique multi
  exact sample.bind' next

end RCSModel.Soundness.BusSlot
end
