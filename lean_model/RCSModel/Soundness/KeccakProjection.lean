module

public import RCSModel.Soundness.KeccakWeights

/-! Exact native linear-projection computation and its deferred-record effect.
No advice is needed by standalone verification; deferred child verification
uses the same operation with one external matrix obligation per nontrivial map. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakProjection

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr RCSModel.Standalone

/-- The only state effect of a computed nontrivial projection is the exact
matrix claim recorded for later accumulation. -/
def record (claim : ChiClaim) (input : List E) (value : E) (state : RoundState) : RoundState :=
  match claim.beta with
  | none => state
  | some beta =>
    {state with
      advice := state.advice.map (·.drop 1)
      obligations := state.obligations++[⟨claim.output,beta,input,value⟩]}

theorem project_computed (claim : ChiClaim) (weights input : List E) (state : RoundState)
    (native : state.advice = none) :
    (claim.project weights input).run state =
      VerifierProgram.ret (dot weights ((eqKernel input).take 1600),
        record claim input (dot weights ((eqKernel input).take 1600)) state) := by
  cases beta : claim.beta with
  | none => simp [ChiClaim.project,beta,record,StateT.run_pure]
  | some beta =>
    simp [ChiClaim.project,beta,native,record,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_map,VerifierProgram.bind,VerifierProgram.pure_eq]
    rfl

theorem record_advice_none (claim : ChiClaim) (input : List E) (value : E) (state : RoundState)
    (native : state.advice = none) : (record claim input value state).advice = none := by
  cases beta : claim.beta <;> simp [record,beta,native]

end RCSModel.Soundness.KeccakProjection
end
