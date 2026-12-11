module

public import RCSModel.Soundness.ChannelSampling

/-! The commitment suffix starting before the last R1CS and bus batching challenges. -/

@[expose] public section
namespace RCSModel.Soundness.ChannelBatch

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Soundness.MatrixAction RCSModel.Soundness.Opening
open scoped ENNReal

theorem moves_batch (g : GateResult) (r : ChannelReads) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (batchChannels g r) := by
  rw [program_eq]
  exact Moves.seq' (Moves.sampleN _) fun _ _ ↦ trivial

/-- One shared candidate for ordinary or RMFE gates, both port claims and every endpoint.
A false input that survives the entire suffix yields a false returned tensor claim. -/
noncomputable def batchOpeningSpec {s : Standalone.Layout} (valid : s.valid = true)
    (keyOk : s.key.admissible = true) (W : Word) (g : GateResult) (r : ChannelReads)
    (width : WellSized r) (ood : StackClaim)
    (unique : (answering s.stack s.statement.logInvRate.toNat W ood).Subsingleton)
    (multi : IsMultiaffine s.stack ood.1) :
    Spec (batchChannels g r >>= fun out ↦ openGateWitness s out ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
        ∀ q ∈ answering s.stack s.statement.logInvRate.toNat W ood, badReads s (candidateWords q) g r)
      (fun tensor _ ↦ s.key.freshValue tensor ≠ tensor.value) εmsg (1/(Fintype.card E : ℝ≥0∞)) 0 := by
  classical
  let rate := s.statement.logInvRate.toNat
  let S := answering s.stack rate W ood
  let root := rootShape s.stack rate W
  let bad := ∀ q ∈ S, badReads s (candidateWords q) g r
  let post := fun out ↦ ∀ q ∈ S, gateDisagrees s (candidateWords q) out
  have start : Spec (batchChannels g r) (fun _ ↦ bad) (fun out _ ↦ post out)
      εmsg (1/(Fintype.card E : ℝ≥0∞)) 0 := by
    by_cases live : S.Nonempty
    · let q := live.choose
      have selected : q ∈ S := live.choose_spec
      exact (batchSpec s keyOk (candidateWords q) g r width).mono (fun _ h ↦ h q selected)
        (fun _ _ wrong x hx ↦ (unique selected hx) ▸ wrong) le_rfl le_rfl le_rfl
    · exact (returnsSpec _).mono (fun _ _ ↦ trivial) (fun _ _ _ x hx ↦ (live ⟨x,hx⟩).elim)
        le_rfl zero_le le_rfl
  have saved := EndToEnd.Sound.Spec.frame start root
    (keep_commits (moves_batch g r) (fun cs ↦ ShapeOK₀ s.stack rate cs ∧ wordOf cs 0 = W))
  exact (saved.mono (Post' := fun out h ↦ root h ∧ post out)
    (fun _ h ↦ ⟨h.2,h.1⟩) (fun _ _ h ↦ ⟨h.2,h.1⟩) le_rfl le_rfl le_rfl).bind'
    fun out ↦ gateOpeningSpec valid W out ood unique multi

end RCSModel.Soundness.ChannelBatch
end
