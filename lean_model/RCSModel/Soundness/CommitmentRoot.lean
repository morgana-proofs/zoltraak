module

public import RCSModel.Soundness.CommitmentTail
import LeanVM.Protocol.EndToEnd.Front.CommitDoom

/-! The first out-of-domain opening in the RCS transcript binds at most one candidate of the
original commitment before the gate, permutation and tiling prover messages are read. -/

@[expose] public section
namespace RCSModel.Soundness.Opening

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open scoped ENNReal

/-- Candidates of one root that answer the actual OOD claim. -/
def answering (μ rate : Nat) (W : Word) (ood : StackClaim) : Set (Column μ) :=
  {q | q ∈ Candidates μ rate (thr0Of μ rate) W ∧ StackClaim.Holds μ ood q}

/-- The deployed OOD grind and per-shape list bound instantiate the native `readOod` spec.
The root stays fixed, and any subsequent subprotocols face at most one answering column. -/
noncomputable def oodSpecOfShape {μ rate : Nat} (adm : Whir.Admissible μ rate) (W : Word) :
    Spec (readOod μ)
      (fun h ↦ ShapeOK₀ μ rate (commits h) ∧ wordOf (commits h) 0 = W)
      (fun ood h ↦ (ShapeOK₀ μ rate (commits h) ∧ wordOf (commits h) 0 = W) ∧
        (answering μ rate W ood).Subsingleton ∧ IsMultiaffine μ ood.1)
      εmsg 0 εmsg := by
  let J := fun cs ↦ ShapeOK₀ μ rate cs ∧ wordOf cs 0 = W
  have positive : μ ≠ 0 := by have h := adm.1; simp only [Whir.minLogStack] at h; omega
  have bound := ood_row adm
  rw [countBits_eq] at bound
  refine (commitOodSpec thr0Of positive (candidates_facts adm) J ?_ ?_ le_rfl).mono
    (fun _ h ↦ h) ?_ le_rfl le_rfl le_rfl
  · apply div_card_lt_one
    exact bound.trans (Nat.pow_le_pow_right (by decide) (by decide))
  · rw [add_zero]
    exact discount_le _ _ bound
  · rintro _ h ⟨z,v,rfl,hz,root,sep⟩
    have word := shape_word root.1
    rw [root.2] at word
    rw [firstCands_eq word] at sep
    refine ⟨root,?_,?_⟩
    · rintro q ⟨hq,hy⟩ q' ⟨hq',hy'⟩
      by_contra ne
      exact sep q hq q' hq' ne (hy.trans hy'.symm)
    · change IsMultiaffine μ (eqEval z)
      rw [← hz]
      exact isMultiaffine_eqEval z

/-- With the early OOD postcondition, the candidate recovered by the closing phase agrees
with any candidate selected before executing the GKR and tiling rounds. -/
theorem same_column {μ rate : Nat} {W : Word} {ood : StackClaim}
    (pinned : (answering μ rate W ood).Subsingleton)
    {early late : Column μ} (selected : early ∈ answering μ rate W ood)
    (candidate : late ∈ Candidates μ rate (thr0Of μ rate) W)
    {p sv} (closed : matchesSlices p sv ood late) :
    early = late ∧ packedSlice early p = sv := by
  have eq := pinned selected ⟨candidate,closed.2⟩
  exact ⟨eq,eq ▸ closed.1⟩

end RCSModel.Soundness.Opening
end
