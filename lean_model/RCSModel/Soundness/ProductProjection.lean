module

public import LeanVM.Protocol.Keccak.Layer

/-! The shared degree-46 RMFE product check. The local projection equation
determines whether the coefficients read before the grind could be honest. -/
@[expose] public section
namespace RCSModel.Soundness.ProductProjection

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

def program (check : List E → Prop) [DecidablePred check] : VerifierProgram (E × E) := do
  let coeff ← VerifierProgram.readScalars productBits
  VerifierProgram.require (check coeff)
  VerifierProgram.grindProofOfWork (grindingBits (productBits-1))
  let xi ← VerifierProgram.sampleChallenge
  return (xi,polyEval coeff xi)

noncomputable def specification {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L)
    (check : List E → Prop) [DecidablePred check] (front carry : β → Prop)
    (honest : β → Polynomial E) (degree : ∀ q, (honest q).natDegree ≤ 46)
    (consistent : ∀ q coeff, (∀ i < 47, coeff.getD i 0 = (honest q).coeff i) → check coeff → front q)
    (budget : (2 : ENNReal)⁻¹ ^ grindingBits (productBits-1) * ((L : ENNReal)*errE 46) ≤ ε) :
    Spec (program check) (Doomed C (fun q ↦ front q ∧ carry q))
      (fun result h ↦ Doomed C (fun q ↦ result.2 = (honest q).eval result.1 ∧ carry q) h) ε 0 0 := by
  unfold program
  have zero : (0 : ENNReal) ≤ ε := zero_le
  have grind : grindingBits (productBits-1) ≠ 0 := by rw [grindingBits_product]; norm_num
  refine (doomReadN (T := 0) stable _ zero 46).bind' fun coeff => ?_
  refine (Spec.require
    (Pre := fun h => coeff.length = 47 ∧ Doomed C (fun candidate =>
      front candidate ∧ carry candidate) h)
    (Post := fun _ h => coeff.length = 47 ∧ Doomed C (fun candidate =>
      (∀ i < 47, coeff.getD i 0 = (honest candidate).coeff i) ∧ carry candidate) h)
    (fun _ before checked => ⟨before.1,Doomed.mono before.2 fun candidate ⟨correct,kept⟩ =>
      ⟨consistent candidate coeff correct checked,kept⟩⟩)).bind' fun _ => ?_
  refine ((doomGrind (T := (L : ENNReal)*errE 46+0) stable _ (coeff.length = 47)
      (grindingBits (productBits-1)) (by simpa only [add_zero] using budget)).mono
    (fun _ h => h) (fun _ _ h => h) le_rfl (by simp [grind]) le_rfl).bind' fun _ => ?_
  by_cases length : coeff.length = 47
  · refine ((doomSample (εmax := ε) (T := 0) stable size _
      (fun xi candidate => polyEval coeff xi = (honest candidate).eval xi ∧ carry candidate)
      (errE 46) (fun candidate wrong => ?_)).mono
        (fun _ before => before.2) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun xi => ?_
    · by_cases kept : carry candidate
      · exact (avgE_mono fun xi => indE_mono fun equal => equal.1).trans
          (s_escape length (degree candidate) (fun correct => wrong ⟨correct,kept⟩))
      · exact (avgE_mono fun xi => indE_mono (q := False) fun equal => kept equal.2).trans
          ((avgE_le_of_le fun xi => (indE_of_not not_false).le).trans zero_le)
    · exact (Spec.ret (xi,polyEval coeff xi)).mono (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ before => length before.1) (fun _ _ h => h) le_rfl zero_le le_rfl

end RCSModel.Soundness.ProductProjection
end
