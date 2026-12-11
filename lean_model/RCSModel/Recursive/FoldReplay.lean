module

public import RCSModel.Recursive.ComponentsFoldDuplex

/-! Replay a single batched sumcheck from its two field words per round.
The supplied events drive the pinned standalone verifier through to its return. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

def foldNextState (s : KeccakState) (c q : E) : KeccakState :=
  keccakF1600 (duplexInput ⟨s,[(c,dsObserve),(q,dsObserve)],none⟩)

structure FoldReplay where
  point : List E
  claim : E
  state : KeccakState
  events : List Ev

noncomputable def replayFold (state : KeccakState) (claim : E) : List (E × E) → FoldReplay
  | [] => ⟨[],claim,state,[]⟩
  | (c,q)::tail =>
    let next := foldNextState state c q
    let r := challengeOf next
    let rest := replayFold next ((Accumulator.TensorSemantics.roundPolynomial claim c q).eval r) tail
    ⟨r::rest.point,rest.claim,rest.state,.read c :: .read q :: .sample r :: rest.events⟩

/-- The full sumcheck executes once for any round count; challenge field
elements are squeezed from the recursively updated Keccak state. -/
theorem replay_fold_sumcheck {α : Type} (state : KeccakState) (claim : E) (coeffs : List (E × E))
    (k : List E × E → VerifierProgram α) :
    let result := replayFold state claim coeffs
    ((sumcheck claim 3 (List.replicate coeffs.length none)).bind k).after result.events =
      some (k (result.point,result.claim)) := by
  induction coeffs generalizing state claim k with
  | nil => simp [sumcheck,replayFold,VerifierProgram.after,Pure.pure]
  | cons pair tail ih =>
    obtain ⟨c,q⟩ := pair
    let next := foldNextState state c q
    let r := challengeOf next
    have step := ih next ((Accumulator.TensorSemantics.roundPolynomial claim c q).eval r)
      (fun x ↦ k (r::x.1,x.2))
    simpa only [replayFold,List.length_cons,List.replicate_succ,sumcheck,Accumulator.TensorSemantics.roundProgram_eq,
      Bind.bind,VerifierProgram.bind,VerifierProgram.sampleChallenge,VerifierProgram.after,
      Pure.pure,VerifierProgram.bind_assoc,Accumulator.TensorSemantics.roundPolynomial_eval,next,r] using step

end RCSModel.Recursive.Components
