module

public import RCSModel.Accumulator.BatchTargets
public import RCSModel.Accumulator.Batching

/-! Complete interactive accumulation: independent batching followed by one
adaptive quadratic sumcheck on the actual T/K terminal. This is the ideal
challenge game to which a Fiat–Shamir/duplex transport must connect. -/
@[expose] public section
namespace RCSModel.Accumulator.TensorSemantics

open LeanVM.Parameters LeanVM.Protocol.Verifier OracleComp
open scoped ENNReal

def claimedValues (children : List FoldChild) : List E := children.flatMap FoldChild.values

def trueValues (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild) : List E :=
  children.flatMap (actualValues s tensor keccak)

theorem trueValues_length (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild) :
    (trueValues s tensor keccak children).length = (claimedValues children).length := by
  induction children with
  | nil => rfl
  | cons child rest ih =>
    simp only [trueValues,claimedValues,List.flatMap_cons,List.length_append] at ih ⊢
    rw [actualValues_length,FoldChild.values_length,ih]

def inputErrors (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild)
    (i : Fin (claimedValues children).length) : E :=
  (claimedValues children).getD i 0-(trueValues s tensor keccak children).getD i 0

theorem dot_ofFn (values : List E) (n : Nat) (length : values.length = n) (weights : Fin n → E) :
    dot values (List.ofFn weights) = ∑ i, weights i*values.getD i 0 := by
  rw [dot_eq_sum_left,length,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.getD_some]
  rw [mul_comm]

theorem input_error_identity (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild)
    (weights : Fin (claimedValues children).length → E) :
    Batching.linear (inputErrors s tensor keccak children) weights =
      dot (claimedValues children) (List.ofFn weights)-
        Cube.sum (max s.tensorBits matrixBits)
          (Cube.joint s children (List.ofFn weights) (evaluate tensor) (evaluate keccak)) := by
  rw [joint_cube_target]
  change _ = dot (claimedValues children) (List.ofFn weights)-dot (trueValues s tensor keccak children) (List.ofFn weights)
  rw [dot_ofFn _ _ rfl,
    dot_ofFn _ _ (trueValues_length s tensor keccak children)]
  simp only [Batching.linear,inputErrors,Finset.sum_sub_distrib,mul_sub]

set_option linter.concreteInstances false
variable [SampleableType E]

/-- The strategy receives every batch coefficient before choosing any round
message, and may adapt to all subsequent sumcheck challenges. -/
noncomputable def idealGame (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild)
    (strategy : (Fin (claimedValues children).length → E) →
      Interactive.Strategy E (max s.tensorBits matrixBits)) : ProbComp Bool := do
  let weights ← $ᵗ (Fin (claimedValues children).length → E)
  let scalars := List.ofFn weights
  Interactive.execute (Cube.family (joint_quadratic s children scalars tensor keccak).presentation)
    (max s.tensorBits matrixBits) (strategy weights) ⟨max s.tensorBits matrixBits,[],1⟩
    (dot (claimedValues children) scalars)

set_option linter.concreteInstances false in
/-- Full adaptive interactive soundness, including the single random-linear
batch of all errors. An input claim must be false; the output test uses valid
deferred T/K evaluations, as in the sumcheck's actual terminal. -/
theorem idealGame_soundness (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild)
    (strategy : (Fin (claimedValues children).length → E) →
      Interactive.Strategy E (max s.tensorBits matrixBits))
    (wrong : ∃ i, inputErrors s tensor keccak children i ≠ 0) :
    Pr{let accepted ← idealGame s tensor keccak children strategy}[accepted = true] ≤
      1/(Fintype.card E : ENNReal) +
        ((max s.tensorBits matrixBits : Nat) : ENNReal)*(2/(Fintype.card E : ENNReal)) := by
  unfold idealGame
  have conditional := prEvent_bind_le_prEvent_add ($ᵗ (Fin (claimedValues children).length → E))
    (fun weights ↦ Interactive.execute
      (Cube.family (joint_quadratic s children (List.ofFn weights) tensor keccak).presentation)
      (max s.tensorBits matrixBits) (strategy weights) ⟨max s.tensorBits matrixBits,[],1⟩
      (dot (claimedValues children) (List.ofFn weights)))
    (fun weights ↦ Batching.linear (inputErrors s tensor keccak children) weights = 0)
    (fun accepted ↦ accepted = true) (fun weights nonzero ↦ by
      apply joint_sumcheck_soundness
      intro equal
      apply nonzero
      rw [input_error_identity,equal,sub_self])
  exact conditional.trans (add_le_add (Batching.collision_probability_le _ _ wrong) le_rfl)

noncomputable def honestBatchStrategy (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild)
    (weights : Fin (claimedValues children).length → E) : Interactive.Strategy E (max s.tensorBits matrixBits) :=
  Interactive.honestStrategy (Cube.family (joint_quadratic s children (List.ofFn weights) tensor keccak).presentation)
    (max s.tensorBits matrixBits) ⟨max s.tensorBits matrixBits,[],1⟩

set_option linter.concreteInstances false in
/-- Honest completeness for the entire interactive accumulator, after batching
all valid incoming claims once. It holds for every outcome in the support. -/
theorem idealGame_honest_support (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild)
    (valid : ∀ child ∈ children, ValidChild s tensor keccak child) :
    ∀ accepted ∈ support (idealGame s tensor keccak children (honestBatchStrategy s tensor keccak children)),
      accepted = true := by
  intro accepted member
  obtain ⟨weights,_,member⟩ := MonadAttach.mem_support_bind.mp member
  dsimp only at member
  have target := valid_joint_target s children (List.ofFn weights) tensor keccak valid
  have same : dot (claimedValues children) (List.ofFn weights) =
      (Cube.family (joint_quadratic s children (List.ofFn weights) tensor keccak).presentation).actual
        ⟨max s.tensorBits matrixBits,[],1⟩ := by
    simpa only [claimedValues,Cube.family,Cube.actual_initial] using target.symm
  rw [same] at member
  exact Interactive.honest_support _ _ _ accepted member

set_option linter.concreteInstances false in
/-- Probability-one honest completeness in the same ideal game as soundness. -/
theorem idealGame_completeness (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild)
    (valid : ∀ child ∈ children, ValidChild s tensor keccak child) :
    Pr{let accepted ← idealGame s tensor keccak children (honestBatchStrategy s tensor keccak children)}[accepted = true] = 1 :=
  prEvent_eq_one_of_forall_mem_support _ _ (idealGame_honest_support s tensor keccak children valid)

end RCSModel.Accumulator.TensorSemantics
end
