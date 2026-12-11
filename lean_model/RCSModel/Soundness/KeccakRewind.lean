module

public import RCSModel.Soundness.KeccakRound

/-! The actual reverse round traversal used by the native prefix. Every
intermediate claim is introduced at its own round, with its true dimensions. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakRewind

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone
open scoped ENNReal

def rewind (count start : Nat) : Nat → ChiClaim → Checks ChiClaim
  | 0,claim => pure claim
  | steps+1,claim => do
    let next ← chiRound count (start+steps) false claim
    rewind count start steps next

/-- Concrete states after `depth` rounds in both segments, with padding
masked before the first round and after every subsequent round. -/
def stages (initial : States) (count : Nat) : Nat → States
  | 0 => fun half index wire => if index < count then initial half index wire else false
  | depth+1 => KeccakStates.after (stages initial count depth) count depth

theorem stages_zero (initial : States) (count depth : Nat) :
    KeccakStates.ZeroPadding (stages initial count depth) count := by
  cases depth with
  | zero => intro half index outside wire; simp [stages,Nat.not_lt.mpr outside]
  | succ depth => exact KeccakStates.after_zeroPadding _ _ _

theorem stages_live (initial : States) (count depth half index : Nat) (live : index < count) :
    stages initial count depth half index =
      (List.range depth).foldl
        (fun state d => roundB (keccakRC.getD (d+12*half) 0) state) (initial half index) := by
  induction depth with
  | zero => funext wire; simp [stages,live]
  | succ depth ih =>
    funext wire
    simp only [stages,KeccakStates.after,live,ite_true,ih,List.range_succ,
      List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem rewind_eq (count start steps : Nat) (claim : ChiClaim) :
    rewind count start steps claim = (List.range steps).reverse.foldlM
      (fun c d => chiRound count (start+d) false c) claim := by
  induction steps generalizing claim with
  | zero => rfl
  | succ n ih =>
    simp only [rewind,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.foldlM_cons,ih]

variable {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}

/-- A complete certificate for any finite native reverse traversal. The
semantic transition is equality with the actual masked round function, not an
abstract constraint on the polynomial reported by the prover. -/
noncomputable def specification (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L)
    (carry : β → Prop) (states : β → Nat → States) (count packBits start steps : Nat)
    (zeros : ∀ candidate d, KeccakStates.ZeroPadding (states candidate d) count)
    (transition : ∀ candidate d, KeccakStates.after (states candidate d) count d = states candidate (d+1))
    (fits : count ≤ 16*2^packBits)
    (productBudget : (2 : ENNReal)⁻¹ ^ grindingBits (productBits-1) * ((L : ENNReal)*errE 46) ≤ ε)
    (roundBudget : (L : ENNReal)*errE 3 ≤ ε)
    (betaBudget : (L : ENNReal)*errE 2+T ≤ ε)
    (claim : ChiClaim) (shape : KeccakTerminal.Shape packBits claim)
    (state : RoundState) (native : state.advice = none) :
    Spec ((rewind count start steps claim).run state)
      (Doomed C (fun candidate => KeccakTerminal.TrueClaim (states candidate (start+steps)) packBits claim ∧ carry candidate))
      (fun result h => KeccakTerminal.Shape packBits result.1 ∧ result.2.advice = none ∧
        Doomed C (fun candidate => KeccakTerminal.TrueClaim (states candidate start) packBits result.1 ∧ carry candidate) h)
      ε (if steps=0 then T else 0) T := by
  induction steps generalizing claim state with
  | zero =>
    simp only [ite_true]
    exact (Spec.ret (claim,state)).mono
      (fun _ doom => ⟨shape,native,by simpa using doom⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  | succ n ih =>
    simp only [Nat.succ_ne_zero,ite_false,rewind,StateT.run_bind]
    have enough : (L:ENNReal)*errE 2 + (if n=0 then T else 0) ≤ ε := by
      exact (add_le_add le_rfl (by split <;> simp : (if n=0 then T else 0) ≤ T)).trans betaBudget
    refine ((KeccakRound.shapedSpecification stable size carry
      (fun candidate => states candidate (start+n)) count (start+n) packBits claim shape
      (fun candidate => zeros candidate (start+n)) fits state native productBudget roundBudget
      enough).mono ?_ (fun _ _ h => h)
        le_rfl le_rfl le_rfl).bind' fun next => ?_
    · intro h doom
      simpa only [transition,Nat.add_assoc] using doom
    · by_cases nextShape : KeccakTerminal.Shape packBits next.1
      · by_cases nextNative : next.2.advice = none
        · exact (ih next.1 nextShape next.2 nextNative).mono
            (fun _ before => before.2.2) (fun _ _ h => h) le_rfl le_rfl le_rfl
        · exact Spec.dead.mono (fun _ before => nextNative before.2.1)
            (fun _ _ h => h) le_rfl le_rfl le_rfl
      · exact Spec.dead.mono (fun _ before => nextShape before.1)
          (fun _ _ h => h) le_rfl le_rfl le_rfl

/-- Instantiation with the actual iterated masked Keccak states. There is no
remaining semantic transition or zero-padding hypothesis in this certificate. -/
noncomputable def stagesSpecification (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L)
    (carry : β → Prop) (initial : β → States) (count packBits start steps : Nat)
    (fits : count ≤ 16*2^packBits)
    (productBudget : (2 : ENNReal)⁻¹ ^ grindingBits (productBits-1) * ((L : ENNReal)*errE 46) ≤ ε)
    (roundBudget : (L : ENNReal)*errE 3 ≤ ε)
    (betaBudget : (L : ENNReal)*errE 2+T ≤ ε)
    (claim : ChiClaim) (shape : KeccakTerminal.Shape packBits claim)
    (state : RoundState) (native : state.advice = none) :
    Spec ((rewind count start steps claim).run state)
      (Doomed C (fun candidate => KeccakTerminal.TrueClaim
        (stages (initial candidate) count (start+steps)) packBits claim ∧ carry candidate))
      (fun result h => KeccakTerminal.Shape packBits result.1 ∧ result.2.advice = none ∧
        Doomed C (fun candidate => KeccakTerminal.TrueClaim
          (stages (initial candidate) count start) packBits result.1 ∧ carry candidate) h)
      ε (if steps=0 then T else 0) T :=
  specification stable size carry (fun candidate => stages (initial candidate) count) count packBits start steps
    (fun _ _ => stages_zero _ _ _) (fun _ _ => rfl) fits productBudget roundBudget betaBudget
    claim shape state native

end RCSModel.Soundness.KeccakRewind
end
