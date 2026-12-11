module

public import RCSModel.Soundness.KeccakTerminal

/-! The eleven local-position challenges of the deployed χ reduction use
exactly the donor's cubic wire family, with the native pack order rotated. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakPositions

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front
open RCSModel.Standalone RCSModel.Soundness.KeccakPacking
open scoped ENNReal

noncomputable def specification {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (carry : β → Prop) (states : β → States)
    (packBits : Nat) (xi : E) (weights pack : List E) (value : E)
    (budget : (L : ENNReal)*errE 3 ≤ ε) :
    Spec (sumcheck value 4 (List.replicate 11 none))
      (Doomed C (fun candidate => value = gt (states candidate) packBits xi weights (rotate pack) ∧ carry candidate))
      (fun result h => result.1.length = 11 ∧ Doomed C (fun candidate =>
        result.2 = phi (states candidate) packBits xi weights (rotate pack) result.1 ∧ carry candidate) h) ε 0 0 := by
  refine (sumcheckSpec (T := 0) stable size carry
    (FX_plainFamily packBits xi weights states (rotate pack)) (count := 4) (by norm_num)
    (by norm_num) zero_le (by simpa only [add_zero] using budget) 11 [] value (by simp)).mono ?_ ?_ le_rfl le_rfl le_rfl
  · intro h doomed
    exact doomed.mono fun candidate ⟨correct,kept⟩ => ⟨by rw [FX_nil] at correct; exact correct,kept⟩
  · intro result h reduced
    refine ⟨reduced.1,reduced.2.mono fun candidate ⟨correct,kept⟩ => ?_⟩
    constructor
    · rw [List.nil_append,FX_full _ _ _ _ _ _ reduced.1]
      exact correct
    · exact kept

end RCSModel.Soundness.KeccakPositions
end
