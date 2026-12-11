module

public import RCSModel.Soundness.ChannelBatch

/-! Quantitative compiler certificate for the actual gate-coefficient suffix. The same
previous commitment root and its OOD candidate govern both the matrix and endpoint data. -/
@[expose] public section
namespace RCSModel.Soundness.ChannelBatch

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Soundness.MatrixAction RCSModel.Soundness.Opening
open OracleComp
open scoped ENNReal

def badReads (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (r : ChannelReads) : Prop :=
  (∃ i, errors s w g r i ≠ 0) ∨ ∃ i, endpointError s w g.endpoints i ≠ 0

theorem discrepancy (s : Standalone.Layout) (valid : s.key.admissible = true)
    (w : Nat → UInt64) (g : GateResult) (r : ChannelReads) (width : WellSized r)
    (xs : Fin (size r) → E) :
    let out := fromDraws g r (List.ofFn xs)
    out.target-Cube.sum (1+s.key.inputBits+s.key.componentBits) (contractionTerm s w out) =
      Batching.linear (errors s w g r) xs := by
  dsimp only
  rw [channel_target valid]
  rcases r with ⟨n,b,l,merged⟩
  cases merged with
  | none => exact ordinary_error _ _ _ _ _ _ _
  | some pair =>
    rcases pair with ⟨bw,v⟩
    exact merged_error _ _ _ _ _ _ _ _ (width bw v rfl) _

open Classical in
theorem escape (s : Standalone.Layout) (valid : s.key.admissible = true) (w : Nat → UInt64)
    (g : GateResult) (r : ChannelReads) (width : WellSized r) (bad : badReads s w g r) :
    Pr{let xs ← $ᵗ (Fin (size r) → E)}[¬gateDisagrees s w (fromDraws g r (List.ofFn xs))] ≤
      1/(Fintype.card E : ℝ≥0∞) := by
  by_cases he : ∃ i, endpointError s w g.endpoints i ≠ 0
  · have always (xs : Fin (size r) → E) : gateDisagrees s w (fromDraws g r (List.ofFn xs)) := by
      apply Or.inr
      simpa only [fromDraws,GateResult.withChannels] using he
    simp only [always,not_true_eq_false,prEvent_false]
    exact zero_le
  · have eq (xs : Fin (size r) → E) : (¬gateDisagrees s w (fromDraws g r (List.ofFn xs))) ↔
        Batching.linear (errors s w g r) xs = 0 := by
      rw [← discrepancy s valid w g r width xs,sub_eq_zero]
      simp only [gateDisagrees,not_or,not_not]
      exact and_iff_left (by simpa only [fromDraws,GateResult.withChannels] using he)
    simp only [eq]
    exact Batching.collision_probability_le _ _ (bad.resolve_right he)

/-- Exactly one inverse-field-size leading error for the whole coefficient group, with any
number of incorrect ordinary channels or previously incorrect exceptional endpoints. -/
noncomputable def batchSpec (s : Standalone.Layout) (valid : s.key.admissible = true)
    (w : Nat → UInt64) (g : GateResult) (r : ChannelReads) (width : WellSized r) :
    Spec (batchChannels g r) (fun _ ↦ badReads s w g r) (fun out _ ↦ gateDisagrees s w out)
      εmsg (1/(Fintype.card E : ℝ≥0∞)) 0 := by
  classical
  let post := fun xs ↦ gateDisagrees s w (fromDraws g r xs)
  have small : 1/(Fintype.card E : ℝ≥0∞) < 1 := by
    simpa using EndToEnd.Sound.div_card_lt_one (N := 1) (by decide)
  have bound h (bad : badReads s w g r) :
      VerifierProgram.escRet (fun xs _ ↦ post xs) h [] (RomSpec.samplesFrom (size r) []) ≤
        1/(Fintype.card E : ℝ≥0∞) := by
    rw [RomSpec.escRet_samplesFrom]
    simpa only [post,List.nil_append] using escape s valid w g r width bad
  have sampled := Spec.ofNoMove (εmax := εmsg) (T := 0)
    (fun {_ _ next} _ after ↦ (RomSpec.samplesFrom_only (size r) []).noMove _ next after) small bound
  have same : RomSpec.samplesFrom (size r) [] = VerifierProgram.sampleChallenges (size r) := by
    rw [RomSpec.samplesFrom_eq]
    simp only [List.nil_append]
    exact VerifierProgram.bind_ret _
  rw [program_eq]
  refine ((sampled.congr same).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind'
    fun xs ↦ ?_
  exact Spec.ret (Post := fun out _ ↦ gateDisagrees s w out) (fromDraws g r xs)

end RCSModel.Soundness.ChannelBatch
end
