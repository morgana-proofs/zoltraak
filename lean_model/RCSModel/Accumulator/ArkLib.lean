module

public import RCSModel.Accumulator.Protocol
public import RCSModel.Accumulator.Bounds
public import ArkLib.ProofSystem.Sumcheck.Message.Quadratic
public import Mathlib.Algebra.CharP.Two

/-!
# Connection to ArkLib's compressed quadratic sumcheck messages

The pinned sumcheck reads the constant and quadratic coefficients and reconstructs
its linear coefficient from the running claim. The equality below identifies
that exact evaluator with ArkLib's proved quadratic message model.

`Bounds` gives the local uniform-challenge errors needed for a round-by-round
security certificate. The ROM game still needs a transport from the concrete
record hashing and duplex sponge to the chosen random-oracle challenge model.
ArkLib's legacy `OracleReduction.FiatShamir` files prove completeness. Its newer
`Interaction.Oracle.Security.StateRestorationOracle` supplies a knowledge-bound
theorem once a round extractor, local bounds, and endpoint laws have been proved.
Those certificates and the duplex transport are additional obligations.
-/

@[expose] public section
namespace RCSModel.Accumulator

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- Exact evaluator agreement for the two field elements transmitted per round. -/
theorem quadratic_decode_eq_arklib (claim constant quadratic challenge : E) :
    polyEval [constant,claim+quadratic,quadratic] challenge =
      (_root_.Sumcheck.quadraticOps (R := E)).evaluate claim (constant,quadratic) challenge := by
  change polyEval [constant,claim+quadratic,quadratic] challenge =
    constant + (claim - 2 * constant - quadratic) * challenge + quadratic * challenge ^ 2
  rw [CharTwo.two_eq_zero, zero_mul, sub_zero, CharTwo.sub_eq_add]
  simp only [polyEval,List.foldr_cons,List.foldr_nil,zero_mul,zero_add]
  ring

end RCSModel.Accumulator
end
