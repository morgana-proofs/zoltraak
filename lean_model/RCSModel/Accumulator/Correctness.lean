module

public import RCSModel.Accumulator.Protocol
public import RCSModel.Accumulator.ProgramLogic

/-! Consequences of actual successful accumulator executions. -/
@[expose] public section
namespace RCSModel.Accumulator

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier RCSModel.VerifierProgramLogic

@[simp] theorem FoldChild.values_length (child : FoldChild) :
    child.values.length = child.arity := by
  simp [FoldChild.values, FoldChild.arity]
  omega

/-- Every possible sumcheck return has one coordinate for each executed round. -/
theorem sumcheck_possible_length (count : Nat) (equalities : List (Option E))
    (claim : E) (point : List E) (value : E)
    (h : PossibleReturn (sumcheck claim count equalities) (point,value)) :
    point.length = equalities.length := by
  induction equalities generalizing claim point value with
  | nil =>
    have equal := (possible_ret_iff _ _).mp h
    have first := congrArg Prod.fst equal
    simpa using congrArg List.length first.symm
  | cons equality equalities ih =>
    change PossibleReturn (sumcheckRoundPoly count claim equality >>= fun message => do
      let challenge ← VerifierProgram.sampleChallenge
      let (tail, final) ← sumcheck (polyEval message challenge) count equalities
      pure (challenge :: tail, final)) (point,value) at h
    obtain ⟨message,_,h⟩ := (possible_bind_iff _ _ _).mp h
    obtain ⟨challenge,_,h⟩ := (possible_bind_iff _ _ _).mp h
    obtain ⟨result,hrest,h⟩ := (possible_bind_iff _ _ _).mp h
    have equal := (possible_ret_iff _ _).mp h
    have first : challenge :: result.1 = point := congrArg Prod.fst equal
    rw [← first, List.length_cons, List.length_cons,
      ih (polyEval message challenge) result.1 result.2 hrest]

/-- Returned scalar batches have the requested number of independent samples. -/
theorem samples_possible_length (count : Nat) (values : List E)
    (h : PossibleReturn (VerifierProgram.sampleChallenges count) values) :
    values.length = count := by
  induction count generalizing values with
  | zero =>
    have equal := (possible_ret_iff _ _).mp h
    simpa using congrArg List.length equal.symm
  | succ count ih =>
    change PossibleReturn (VerifierProgram.sampleChallenge >>= fun x => do
      let tail ← VerifierProgram.sampleChallenges count
      pure (x :: tail)) values at h
    obtain ⟨x,_,h⟩ := (possible_bind_iff _ _ _).mp h
    obtain ⟨tail,htail,h⟩ := (possible_bind_iff _ _ _).mp h
    have equal := (possible_ret_iff _ _).mp h
    rw [← equal,List.length_cons,ih tail htail]

/-- The protocol transcript information needed by the algebraic soundness layer. -/
structure ReductionTrace (s : Shape) (children : List FoldChild) (pair : MatrixPair) where
  weights : List E
  point : List E
  running : E
  weights_length : weights.length = children.foldl (fun n c ↦ n+c.arity) 0
  point_length : point.length = max s.tensorBits matrixBits
  sumcheck_path : PossibleReturn
    (sumcheck (dot (children.flatMap FoldChild.values) weights) 3
      (List.replicate (max s.tensorBits matrixBits) none)) (point,running)
  terminal : running = terminalValue s children weights point pair.tensor.value pair.keccakValue
  program_id : pair.tensor.programId = s.programId
  tensor_point : pair.tensor.point = point.take s.tensorBits
  keccak_point : pair.keccakPoint = point.take matrixBits

/-- Every success path of the actual fold program supplies the terminal equality
and both output claims at the sumcheck point. -/
theorem foldProgram_possible_trace (s : Shape) (children : List FoldChild) (pair : MatrixPair)
    (h : PossibleReturn (foldProgram s children) pair) :
    (children ≠ [] ∧ ∀ child ∈ children, child.WellFormed s) ∧
      Nonempty (ReductionTrace s children pair) := by
  unfold foldProgram at h
  obtain ⟨u,hu,h⟩ := (possible_bind_iff _ _ _).mp h
  cases u
  have valid := (possible_require_iff _).mp hu
  obtain ⟨weights,hweights,h⟩ := (possible_bind_iff _ _ _).mp h
  obtain ⟨result,hsum,h⟩ := (possible_bind_iff _ _ _).mp h
  obtain ⟨tensor,_,h⟩ := (possible_bind_iff _ _ _).mp h
  obtain ⟨keccak,_,h⟩ := (possible_bind_iff _ _ _).mp h
  obtain ⟨u,hterminal,h⟩ := (possible_bind_iff _ _ _).mp h
  cases u
  have terminal := (possible_require_iff _).mp hterminal
  have equal := (possible_ret_iff _ _).mp h
  subst pair
  refine ⟨valid, ⟨{
    weights := weights
    point := result.1
    running := result.2
    weights_length := samples_possible_length _ _ hweights
    point_length := ?_
    sumcheck_path := hsum
    terminal := terminal
    program_id := rfl
    tensor_point := rfl
    keccak_point := rfl }⟩⟩
  simpa using sumcheck_possible_length 3 _ _ _ _ hsum

/-- Successful byte-level execution has the structural reduction trace above. -/
theorem fold_run_success_trace (π : KeccakState → KeccakState) (s : Shape)
    (children : List FoldChild) (initial final : VerifierProgramState) (pair : MatrixPair)
    (h : run (m := Id) π (foldProgram s children) initial = some (pair,final)) :
    (children ≠ [] ∧ ∀ child ∈ children, child.WellFormed s) ∧
      Nonempty (ReductionTrace s children pair) :=
  foldProgram_possible_trace s children pair (run_success_possible π _ initial final pair h)

/-- The complete seeded byte-level API also yields the same reduction trace. -/
theorem runFoldWith_success_trace (π : KeccakState → KeccakState) (s : Shape)
    (children : List FoldChild) (proof : Proof) (pair : MatrixPair)
    (h : runFoldWith (m := Id) π s children proof = some pair) :
    (children ≠ [] ∧ ∀ child ∈ children, child.WellFormed s) ∧
      Nonempty (ReductionTrace s children pair) := by
  unfold runFoldWith at h
  dsimp only [Bind.bind, Id.instMonad] at h
  split at h
  · contradiction
  · split at h
    · rename_i output state executed
      split at h
      · cases h
        exact fold_run_success_trace π s children _ state _ executed
      · contradiction
    · contradiction

/-- Returned matrix obligations refer to exactly the two matrices' dimensions. -/
theorem ReductionTrace.output_dimensions (s : Shape) (children : List FoldChild)
    (pair : MatrixPair) (trace : ReductionTrace s children pair) :
    pair.tensor.point.length = s.tensorBits ∧ pair.keccakPoint.length = matrixBits := by
  constructor
  · rw [trace.tensor_point, List.length_take, trace.point_length]
    exact min_eq_left (Nat.le_max_left _ _)
  · rw [trace.keccak_point, List.length_take, trace.point_length]
    exact min_eq_left (Nat.le_max_right _ _)

/-- If both returned obligations are discharged by the actual matrix evaluator,
the terminal sumcheck value equals the corresponding honest joint summand. -/
theorem ReductionTrace.terminal_of_valid_outputs (s : Shape) (children : List FoldChild)
    (pair : MatrixPair) (trace : ReductionTrace s children pair)
    (tensor keccak : List E → E)
    (tensorValid : pair.tensor.value = tensor pair.tensor.point)
    (keccakValid : pair.keccakValue = keccak pair.keccakPoint) :
    trace.running = terminalValue s children trace.weights trace.point
      (tensor (trace.point.take s.tensorBits)) (keccak (trace.point.take matrixBits)) := by
  simpa [tensorValid, keccakValid, trace.tensor_point, trace.keccak_point] using trace.terminal

end RCSModel.Accumulator
end
