module

public import RCSModel.Accumulator.IdealGame

/-! The accumulator's exact compressed quadratic byte format, interpreted with
independent challenges. Final acceptance includes EOF and valid output claims. -/
@[expose] public section
namespace RCSModel.Accumulator.TensorSemantics

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile OracleComp
open scoped ENNReal

noncomputable def roundPolynomial (claim constant quadratic : E) : Polynomial E :=
  Polynomial.C constant+Polynomial.C (claim+quadratic)*Polynomial.X+
    Polynomial.C quadratic*Polynomial.X^2

theorem roundPolynomial_eval (claim constant quadratic r : E) :
    (roundPolynomial claim constant quadratic).eval r = polyEval [constant,claim+quadratic,quadratic] r := by
  simp only [roundPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_pow,polyEval,List.foldr_cons,List.foldr_nil]
  ring

theorem roundPolynomial_degree (claim constant quadratic : E) :
    (roundPolynomial claim constant quadratic).natDegree ≤ 2 := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le (by simp only [Polynomial.natDegree_C]; omega)
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega)))
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp only [Polynomial.natDegree_X_pow]; exact le_rfl)

theorem roundPolynomial_sum (claim constant quadratic : E) :
    (roundPolynomial claim constant quadratic).eval 0+(roundPolynomial claim constant quadratic).eval 1 = claim := by
  simp only [roundPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_pow,zero_pow (by decide : 2 ≠ 0),one_pow,
    mul_zero,add_zero,mul_one]
  have double : (2:E) = 0 := CharTwo.two_eq_zero
  linear_combination (constant+quadratic)*double

/-- Exactly two consecutive native scalar reads, the same as plain degree-two
sumcheck; its degree-two proof-of-work setting is zero. -/
noncomputable def readRound (claim : E) (proof : Proof) : Option (Polynomial E × Proof) :=
  match takeScalar proof with
  | none => none
  | some (constant,rest) => match takeScalar rest with
    | none => none
    | some (quadratic,rest) => some (roundPolynomial claim constant quadratic,rest)

theorem readRound_valid (claim : E) (proof rest : Proof) (poly : Polynomial E)
    (read : readRound claim proof = some (poly,rest)) :
    poly.natDegree ≤ 2 ∧ poly.eval 0+poly.eval 1 = claim := by
  unfold readRound at read
  cases first : takeScalar proof with
  | none => simp [first] at read
  | some pair =>
    cases second : takeScalar pair.2 with
    | none => simp [first,second] at read
    | some pair' =>
      simp only [first,second,Option.some.injEq,Prod.mk.injEq] at read
      rw [← read.1]
      exact ⟨roundPolynomial_degree _ _ _,roundPolynomial_sum _ _ _⟩

theorem roundProgram_eq (claim : E) : sumcheckRoundPoly 3 claim none =
    VerifierProgram.read (fun constant ↦ VerifierProgram.read (fun quadratic ↦
      VerifierProgram.ret [constant,claim+quadratic,quadratic])) := by
  simp [sumcheckRoundPoly,VerifierProgram.readScalar,VerifierProgram.readScalars,
    VerifierProgram.grindProofOfWork,show grindingBits 2 = 0 by decide,
    Bind.bind,VerifierProgram.bind,sumE]

/-- Native compiled execution consumes exactly the same coefficient bytes as
readRound. The sponge may permute while absorbing; it never changes the cursor. -/
theorem native_round_reads (π : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState)
    (claim : E) (initial final : VerifierProgramState) (message : List E)
    (executed : run (m := Id) π (sumcheckRoundPoly 3 claim none) initial = some (message,final)) :
    ∃ constant quadratic, message = [constant,claim+quadratic,quadratic] ∧
      readRound claim initial.proof = some (roundPolynomial claim constant quadratic,final.proof) := by
  rw [roundProgram_eq] at executed
  simp only [run] at executed
  split at executed
  · rename_i constant rest first ground
    dsimp only [Bind.bind,Id.instMonad] at executed
    split at executed
    · rename_i quadratic rest' second ground'
      cases executed
      exact ⟨constant,quadratic,rfl,by simp [readRound,first,second]⟩
    · contradiction
  · contradiction

def byteFinish (s : Shape) (children : List FoldChild) (weights : List E)
    (tensor keccak : List SparseEntry) (point : List E) (claim : E) (proof : Proof) : Bool :=
  match takeScalar proof with
  | none => false
  | some (vt,rest) => match takeScalar rest with
    | none => false
    | some (vk,rest) => decide (rest = [] ∧ claim = terminalValue s children weights point vt vk ∧
      vt = evaluate tensor (point.take s.tensorBits) ∧ vk = evaluate keccak (point.take matrixBits))

theorem byteFinish_valid (s : Shape) (children : List FoldChild) (weights : List E)
    (tensor keccak : List SparseEntry) (point : List E) (claim : E) (proof : Proof)
    (accepted : byteFinish s children weights tensor keccak point claim proof = true) :
    claim = Cube.joint s children weights (evaluate tensor) (evaluate keccak) point := by
  unfold byteFinish at accepted
  split at accepted
  · contradiction
  · split at accepted
    · contradiction
    · have check := of_decide_eq_true accepted
      simpa only [Cube.joint,check.2.2.1,check.2.2.2] using check.2.1

set_option linter.concreteInstances false
variable [SampleableType E]

/-- The prover strategy exposed by a fixed proof byte stream. Malformed reads
are rejected by byteRun, so their arbitrary fallback strategy is immaterial. -/
noncomputable def byteStrategy : (rounds : Nat) → E → Proof → Interactive.Strategy E rounds
  | 0, _, _ => PUnit.unit
  | n+1, claim, proof => match readRound claim proof with
    | none => pure (0,fun _ ↦ byteStrategy n 0 [])
    | some (poly,rest) => pure (poly,fun r ↦ byteStrategy n (poly.eval r) rest)

noncomputable def byteRun (s : Shape) (children : List FoldChild) (weights : List E)
    (tensor keccak : List SparseEntry) : Nat → List E → E → Proof → ProbComp Bool
  | 0, point, claim, proof => pure (byteFinish s children weights tensor keccak point claim proof)
  | n+1, point, claim, proof => match readRound claim proof with
    | none => pure false
    | some (poly,rest) => do
      let r ← $ᵗ E
      byteRun s children weights tensor keccak n (point++[r]) (poly.eval r) rest

/-- Every accepted exact-format byte execution is accepted by a strategy in
the already-proved adaptive sumcheck game. This retains EOF and output validity. -/
theorem byteRun_le_strategy (s : Shape) (children : List FoldChild) (weights : List E)
    (tensor keccak : List SparseEntry) (n : Nat) (point : List E) (claim : E) (proof : Proof) :
    Pr{let accepted ← byteRun s children weights tensor keccak n point claim proof}[accepted = true] ≤
      Pr{let accepted ← (Interactive.execute
        (Cube.family (joint_quadratic s children weights tensor keccak).presentation) n
        (byteStrategy n claim proof) ⟨n,point,1⟩ claim)}[accepted = true] := by
  induction n generalizing point claim proof with
  | zero =>
    by_cases accepted : byteFinish s children weights tensor keccak point claim proof = true
    · have actual := byteFinish_valid s children weights tensor keccak point claim proof accepted
      simp only [byteRun,accepted,prEvent_pure,ite_true]
      simp [Interactive.execute,Cube.family,Cube.actual_terminal,actual]
    · have rejected := Bool.eq_false_of_not_eq_true accepted
      simp only [byteRun,rejected,prEvent_pure,Bool.false_eq_true,ite_false]
      exact zero_le
  | succ n ih =>
    cases read : readRound claim proof with
    | none => simp only [byteRun,read,prEvent_pure,Bool.false_eq_true,ite_false]; exact zero_le
    | some pair =>
      obtain ⟨degree,total⟩ := readRound_valid claim proof pair.2 pair.1 read
      simp only [byteRun,byteStrategy,read,Interactive.execute,pure_bind,degree,total,and_self,ite_true]
      apply prEvent_bind_mono_of_forall_le
      intro r
      exact ih (point++[r]) (pair.1.eval r) pair.2

noncomputable def byteBatchGame (s : Shape) (tensor keccak : List SparseEntry)
    (children : List FoldChild) (proof : Proof) : ProbComp Bool := do
  let weights ← $ᵗ (Fin (claimedValues children).length → E)
  let scalars := List.ofFn weights
  byteRun s children scalars tensor keccak (max s.tensorBits matrixBits) []
    (dot (claimedValues children) scalars) proof

/-- Soundness of exact byte parsing under ideal independent challenges,
including initial batching, final pair verification and complete consumption. -/
theorem byteBatchGame_soundness (s : Shape) (tensor keccak : List SparseEntry)
    (children : List FoldChild) (proof : Proof)
    (wrong : ∃ i, inputErrors s tensor keccak children i ≠ 0) :
    Pr{let accepted ← byteBatchGame s tensor keccak children proof}[accepted = true] ≤
      1/(Fintype.card E : ENNReal) +
        ((max s.tensorBits matrixBits : Nat) : ENNReal)*(2/(Fintype.card E : ENNReal)) := by
  have bound : Pr{let accepted ← byteBatchGame s tensor keccak children proof}[accepted = true] ≤
      Pr{let accepted ← (idealGame s tensor keccak children
        (fun weights ↦ byteStrategy (max s.tensorBits matrixBits)
          (dot (claimedValues children) (List.ofFn weights)) proof))}[accepted = true] := by
    unfold byteBatchGame idealGame
    apply prEvent_bind_mono_of_forall_le
    intro weights
    exact byteRun_le_strategy s children (List.ofFn weights) tensor keccak _ [] _ proof
  exact bound.trans (idealGame_soundness s tensor keccak children _ wrong)

end RCSModel.Accumulator.TensorSemantics
end
