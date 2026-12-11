module

public import RCSModel.Recursive.FoldReplay
public import LeanVM.Protocol.OpenPruned

/-! Reconstruct the coefficient bytes accepted by the standalone native
sumcheck verifier from the two field elements of each circuit round. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

def coefficientScalars (coeffs : List (E × E)) : List E := coeffs.flatMap fun p ↦ [p.1,p.2]

def coefficientBytes (coeffs : List (E × E)) : Bytes := (coefficientScalars coeffs).flatMap E.toBytes

/-- The native proof cursor consumes exactly the reconstructed coefficients.
Any suffix is left for the continuation and the scalar read log is kept in
its original chronological order. -/
theorem replay_fold_bytes {α : Type} (s : KeccakState) (v : E) (coeffs : List (E × E))
    (k : List E × E → VerifierProgram α) (rest : Bytes) (roots : List (Digest256 × Nat × Nat × Nat)) (log : Read) :
    let result := replayFold s v coeffs
    LeanVM.Protocol.Compile.run (m := Id) keccakF1600 ((sumcheck v 3 (List.replicate coeffs.length none)).bind k)
      ⟨⟨s,[],none⟩,coefficientBytes coeffs ++ rest,roots,log⟩ =
      LeanVM.Protocol.Compile.run (m := Id) keccakF1600 (k (result.point,result.claim)) ⟨⟨result.state,[],none⟩,rest,roots,
        {log with scalars := log.scalars++coefficientScalars coeffs}⟩ := by
  induction coeffs generalizing s v k log with
  | nil =>
    cases log
    simp [replayFold,coefficientBytes,coefficientScalars,sumcheck,VerifierProgram.bind,Pure.pure]
  | cons pair tail ih =>
    obtain ⟨c,q⟩ := pair
    let next := foldNextState s c q
    let r := challengeOf next
    have step := ih next ((Accumulator.TensorSemantics.roundPolynomial v c q).eval r)
      (fun x ↦ k (r::x.1,x.2)) {log with scalars := log.scalars++[c,q]}
    have bytes : coefficientBytes ((c,q)::tail) = c.toBytes++(q.toBytes++coefficientBytes tail) := by
      simp [coefficientBytes,coefficientScalars,List.append_assoc]
    have scalars : coefficientScalars ((c,q)::tail) = c::q::coefficientScalars tail := rfl
    simpa only [replayFold,List.length_cons,List.replicate_succ,sumcheck,Accumulator.TensorSemantics.roundProgram_eq,
      Bind.bind,VerifierProgram.bind,VerifierProgram.sampleChallenge,Pure.pure,VerifierProgram.bind_assoc,bytes,
      List.append_assoc,LeanVM.Protocol.Compile.run,takeScalar_toBytes_append,absorb,rateScalars,dsObserve,List.length_nil,List.length_cons,
      Nat.zero_add,Nat.reduceAdd,Nat.reduceEqDiff,↓reduceIte,List.nil_append,squeeze,duplex,
      Id.instMonad,scalars,List.cons_append,List.nil_append,Accumulator.TensorSemantics.roundPolynomial_eval,next,r,foldNextState]
      using step

/-- Turn a successful event replay into a byte-exact standalone run from the
same Keccak state. Taking the empty suffix also establishes end of proof. -/
theorem native_sumcheck_of_replay (s : KeccakState) (v : E) (n : Nat) (coeffs : List (E × E))
    (len : coeffs.length=n) (point : List E) (target : E)
    (accepted : (sumcheck v 3 (List.replicate n none)).after (replayFold s v coeffs).events = some (.ret (point,target))) :
    ∃ final : VerifierProgramState, final.proof = [] ∧
      LeanVM.Protocol.Compile.run (m := Id) keccakF1600 (sumcheck v 3 (List.replicate n none))
        ⟨⟨s,[],none⟩,coefficientBytes coeffs,[],{}⟩ = some ((point,target),final) := by
  let result := replayFold s v coeffs
  have event := replay_fold_sumcheck s v coeffs VerifierProgram.ret
  dsimp only at event
  rw [VerifierProgram.bind_ret,len,accepted] at event
  have same : (point,target) = (result.point,result.claim) := VerifierProgram.ret.inj (Option.some.inj event)
  have bytes := replay_fold_bytes s v coeffs VerifierProgram.ret [] [] {}
  dsimp only at bytes
  rw [VerifierProgram.bind_ret,len,List.append_nil] at bytes
  rw [same]
  exact ⟨_,rfl,bytes⟩

end RCSModel.Recursive.Components
