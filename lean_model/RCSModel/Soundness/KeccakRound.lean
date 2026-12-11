module

public import RCSModel.Soundness.KeccakLoops

/-! A complete uncoupled native Keccak round: product/projection, all native
pack coordinates, eleven wire coordinates, the terminal χ check and β. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakRound

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone
open scoped ENNReal

def program (count depth : Nat) (claim : ChiClaim) : VerifierProgram ChiClaim := do
  let result ← KeccakProduct.program count depth claim
  let packed ← keccakPackRounds claim.pack result.2
  let localPoint ← sumcheck packed.1 4 (List.replicate 11 none)
  KeccakTerminal.program result.1 claim.weights packed.2 localPoint.1 localPoint.2

theorem native_run (count depth : Nat) (claim : ChiClaim) (state : RoundState)
    (native : state.advice = none) :
    (chiRound count depth false claim).run state = (do
      let result ← KeccakProduct.program count depth claim
      let packed ← keccakPackRounds claim.pack result.2
      let localPoint ← sumcheck packed.1 4 (List.replicate 11 none)
      let next ← KeccakTerminal.program result.1 claim.weights packed.2 localPoint.1 localPoint.2
      return (next,KeccakProjection.record claim localPoint.1
        (dot claim.weights ((eqKernel localPoint.1).take 1600)) state)) := by
  rw [KeccakProduct.chiRound_eq]
  simp only [StateT.run_bind,StateT.run_liftM,bind_assoc,pure_bind]
  apply congrArg (fun f => (KeccakProduct.program count depth claim).bind f)
  funext result
  exact KeccakLoops.tail_run claim result state native

variable {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}

/-- The candidate is a real zero-padded collection of two Keccak segments.
No caller-supplied polynomial, degree, or terminal identity is assumed. -/
noncomputable def specification (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L)
    (carry : β → Prop) (states : β → States) (count depth : Nat) (claim : ChiClaim)
    (half : E) (high : List E) (point : claim.pack = half::high)
    (zeros : ∀ candidate, KeccakStates.ZeroPadding (states candidate) count)
    (width : claim.mu.length = 16) (wide : claim.weights.length = 1600)
    (fits : count ≤ 16*2^high.length)
    (productBudget : (2 : ENNReal)⁻¹ ^ grindingBits (productBits-1) * ((L : ENNReal)*errE 46) ≤ ε)
    (roundBudget : (L : ENNReal)*errE 3 ≤ ε)
    (betaBudget : (L : ENNReal)*errE 2+T ≤ ε) :
    Spec (program count depth claim)
      (Doomed C (fun candidate => claim.value =
        KeccakStates.value (KeccakStates.after (states candidate) count depth) high half claim.mu claim.weights ∧ carry candidate))
      (fun next h => Doomed C (fun candidate =>
        KeccakTerminal.TrueClaim (states candidate) high.length next ∧ carry candidate) h) ε 0 T := by
  unfold program
  refine (KeccakStates.productSpecification stable size carry states count depth claim half high point zeros
    width (by omega) fits productBudget).bind' fun result => ?_
  refine ((KeccakPacking.specification stable size carry states result.1 claim.weights high half result.2 roundBudget).congr ?_).mono
    ?_ (fun _ _ h => h) le_rfl le_rfl le_rfl |>.bind' fun packed => ?_
  · rw [point]
  · intro h doomed
    exact doomed.mono fun candidate ⟨correct,kept⟩ => ⟨by
      simpa only [KeccakProduct.honestPolynomial,KeccakProduct.donorPoint,point,
        List.drop_succ_cons,List.drop_zero,List.headD_cons] using correct,kept⟩
  · refine ((KeccakPositions.specification stable size carry states high.length result.1 claim.weights
      packed.2 packed.1 roundBudget).mono (fun _ before => before.2)
      (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun localPoint => ?_
    by_cases localWidth : localPoint.1.length = 11
    · exact (KeccakTerminal.specification stable size carry states high.length result.1 claim.weights
        packed.2 localPoint.1 localPoint.2 localWidth wide betaBudget).mono
          (fun _ before => before.2) (fun _ _ h => h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ before => localWidth before.1)
        (fun _ _ h => h) le_rfl le_rfl le_rfl

/-- The certificate for the actual stateful native instruction program.
Its postcondition preserves the dimensions and the absence of advice, allowing
round-by-round composition without assuming them again. -/
noncomputable def nativeSpecification (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L)
    (carry : β → Prop) (states : β → States) (count depth : Nat) (claim : ChiClaim)
    (half : E) (high : List E) (point : claim.pack = half::high)
    (zeros : ∀ candidate, KeccakStates.ZeroPadding (states candidate) count)
    (width : claim.mu.length = 16) (wide : claim.weights.length = 1600)
    (fits : count ≤ 16*2^high.length) (state : RoundState) (native : state.advice = none)
    (productBudget : (2 : ENNReal)⁻¹ ^ grindingBits (productBits-1) * ((L : ENNReal)*errE 46) ≤ ε)
    (roundBudget : (L : ENNReal)*errE 3 ≤ ε)
    (betaBudget : (L : ENNReal)*errE 2+T ≤ ε) :
    Spec ((chiRound count depth false claim).run state)
      (Doomed C (fun candidate => KeccakTerminal.TrueClaim
        (KeccakStates.after (states candidate) count depth) high.length claim ∧ carry candidate))
      (fun result h => KeccakTerminal.Shape high.length result.1 ∧ result.2.advice = none ∧
        Doomed C (fun candidate => KeccakTerminal.TrueClaim (states candidate) high.length result.1 ∧ carry candidate) h) ε 0 T := by
  rw [native_run count depth claim state native]
  refine ((KeccakStates.productSpecification stable size carry states count depth claim half high point zeros
    width (by omega) fits productBudget).mono ?_ (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun result => ?_
  · intro h doomed
    exact doomed.mono fun candidate ⟨correct,kept⟩ => ⟨by
      simpa only [KeccakTerminal.TrueClaim,point,KeccakPacking.rotate,List.drop_succ_cons,List.drop_zero,
        List.take_succ_cons,List.take_zero,List.nil_append,KeccakStates.value_eq_claimSum] using correct,kept⟩
  · refine ((KeccakPacking.specification stable size carry states result.1 claim.weights high half result.2 roundBudget).congr ?_).mono
      ?_ (fun _ _ h => h) le_rfl le_rfl le_rfl |>.bind' fun packed => ?_
    · rw [point]
    · intro h doomed
      exact doomed.mono fun candidate ⟨correct,kept⟩ => ⟨by
        simpa only [KeccakProduct.honestPolynomial,KeccakProduct.donorPoint,point,
          List.drop_succ_cons,List.drop_zero,List.headD_cons] using correct,kept⟩
    · by_cases packedWidth : packed.2.length = high.length+1
      · refine ((KeccakPositions.specification stable size carry states high.length result.1 claim.weights
          packed.2 packed.1 roundBudget).mono (fun _ before => before.2)
          (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun localPoint => ?_
        by_cases localWidth : localPoint.1.length = 11
        · refine ((ProgramSpec.withPossible (KeccakTerminal.specification stable size carry states high.length result.1 claim.weights
            packed.2 localPoint.1 localPoint.2 localWidth wide betaBudget)).mono
              (fun _ before => before.2) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun next => ?_
          exact (Spec.ret (next,KeccakProjection.record claim localPoint.1
            (dot claim.weights ((eqKernel localPoint.1).take 1600)) state)).mono
              (fun _ before => ⟨KeccakTerminal.returned_shape result.1 claim.weights packed.2 localPoint.1 localPoint.2
                high.length packedWidth localWidth next before.1,
                KeccakProjection.record_advice_none claim localPoint.1 _ state native,before.2⟩)
              (fun _ _ h => h) le_rfl le_rfl le_rfl
        · exact Spec.dead.mono (fun _ before => localWidth before.1)
            (fun _ _ h => h) le_rfl le_rfl le_rfl
      · exact Spec.dead.mono (fun _ before => packedWidth (by simpa using before.1))
          (fun _ _ h => h) le_rfl le_rfl le_rfl

/-- Shape-based version suitable for iteration: the leading half coordinate
and the remaining instance point are recovered rather than supplied. -/
noncomputable def shapedSpecification (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L)
    (carry : β → Prop) (states : β → States) (count depth packBits : Nat) (claim : ChiClaim)
    (shape : KeccakTerminal.Shape packBits claim)
    (zeros : ∀ candidate, KeccakStates.ZeroPadding (states candidate) count)
    (fits : count ≤ 16*2^packBits) (state : RoundState) (native : state.advice = none)
    (productBudget : (2 : ENNReal)⁻¹ ^ grindingBits (productBits-1) * ((L : ENNReal)*errE 46) ≤ ε)
    (roundBudget : (L : ENNReal)*errE 3 ≤ ε)
    (betaBudget : (L : ENNReal)*errE 2+T ≤ ε) :
    Spec ((chiRound count depth false claim).run state)
      (Doomed C (fun candidate => KeccakTerminal.TrueClaim
        (KeccakStates.after (states candidate) count depth) packBits claim ∧ carry candidate))
      (fun result h => KeccakTerminal.Shape packBits result.1 ∧ result.2.advice = none ∧
        Doomed C (fun candidate => KeccakTerminal.TrueClaim (states candidate) packBits result.1 ∧ carry candidate) h) ε 0 T := by
  cases point : claim.pack with
  | nil => have := shape.2.1; simp only [point,List.length_nil] at this; omega
  | cons half high =>
    have highWidth : high.length = packBits := by have := shape.2.1; simp only [point,List.length_cons] at this; omega
    simpa only [highWidth] using nativeSpecification stable size carry states count depth claim half high point zeros
      shape.1 shape.weights_length (by simpa only [highWidth] using fits) state native productBudget roundBudget betaBudget

end RCSModel.Soundness.KeccakRound
end
