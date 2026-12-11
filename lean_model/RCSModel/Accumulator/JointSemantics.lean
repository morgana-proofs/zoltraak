module

public import RCSModel.Accumulator.WeightSemantics

/-! The deployed two-matrix terminal is an actual quadratic summand, including
all inherited, fresh and Keccak round claims and both zero-padding selectors. -/
@[expose] public section
namespace RCSModel.Accumulator.TensorSemantics

open LeanVM.Parameters LeanVM.Protocol.Verifier

noncomputable def affine_terminal_weights (s : Shape) (children : List FoldChild) (weights : List E) :
    CoordinateAffine (fun point ↦ (terminalWeights s point children weights).1) ×
    CoordinateAffine (fun point ↦ (terminalWeights s point children weights).2) := by
  induction children generalizing weights with
  | nil => exact ⟨.const 0,.const 0⟩
  | cons child rest ih =>
    let w := weights.take child.arity
    let tail := ih (weights.drop child.arity)
    let inheritedT := ((CoordinateAffine.eqEval child.inherited.tensor.point).take s.tensorBits).scale
      (w.getD 0 0)
    let fresh := ((affine_tensor_weight child.fresh s).take s.tensorBits).scale (w.getD 1 0)
    let inheritedK := ((CoordinateAffine.eqEval child.inherited.keccakPoint).take matrixBits).scale
      (w.getD 2 0)
    let rounds := CoordinateAffine.listSum (child.keccak.zip (w.drop 3))
      (fun (q,v) point ↦ v*q.weight (point.take matrixBits))
      (fun (q,v) ↦ ((affine_round_weight q).take matrixBits).scale v)
    exact ⟨(inheritedT.add fresh).add tail.1,(inheritedK.add rounds).add tail.2⟩

theorem terminal_tensor_take (s : Shape) (point : List E) (children : List FoldChild) (weights : List E) :
    (terminalWeights s (point.take s.tensorBits) children weights).1 =
      (terminalWeights s point children weights).1 := by
  induction children generalizing weights with
  | nil => rfl
  | cons child rest ih => simp only [terminalWeights,List.take_take,Nat.min_self,ih]

theorem terminal_keccak_take (s : Shape) (point : List E) (children : List FoldChild) (weights : List E) :
    (terminalWeights s (point.take matrixBits) children weights).2 =
      (terminalWeights s point children weights).2 := by
  induction children generalizing weights with
  | nil => rfl
  | cons child rest ih => simp only [terminalWeights,List.take_take,Nat.min_self,ih]

noncomputable def affine_padded_tensor_weight (s : Shape) (children : List FoldChild) (weights : List E) :
    CoordinateAffine (fun point ↦ (terminalWeights s point children weights).1 *
      eqIndex (point.drop s.tensorBits) 0) :=
  (((affine_terminal_weights s children weights).1).concat
    ((CoordinateAffine.basis 0).congr (fun _ ↦ (eqIndex_eq_basis _ _).symm)) s.tensorBits).congr
      (fun point ↦ by rw [terminal_tensor_take])

noncomputable def affine_padded_keccak_weight (s : Shape) (children : List FoldChild) (weights : List E) :
    CoordinateAffine (fun point ↦ (terminalWeights s point children weights).2 *
      eqIndex (point.drop matrixBits) 0) :=
  (((affine_terminal_weights s children weights).2).concat
    ((CoordinateAffine.basis 0).congr (fun _ ↦ (eqIndex_eq_basis _ _).symm)) matrixBits).congr
      (fun point ↦ by rw [terminal_keccak_take])

noncomputable def quadratic_add {f g : List E → E}
    (a : Cube.CoordinateQuadratic f) (b : Cube.CoordinateQuadratic g) :
    Cube.CoordinateQuadratic (fun point ↦ f point+g point) where
  polynomial bound tail := a.polynomial bound tail+b.polynomial bound tail
  eval bound tail r := by simp [a.eval,b.eval]
  degree bound tail := (Polynomial.natDegree_add_le _ _).trans
    (max_le (a.degree bound tail) (b.degree bound tail))

noncomputable def quadratic_congr {f g : List E → E}
    (a : Cube.CoordinateQuadratic f) (equal : ∀ point, f point = g point) :
    Cube.CoordinateQuadratic g where
  polynomial := a.polynomial
  eval bound tail r := (a.eval bound tail r).trans (equal _)
  degree := a.degree

/-- The true joint accumulator summand has individual degree at most two.
Unlike a degree hypothesis, this constructs the honest round polynomials from
the stored matrix entries and the concrete runtime claim weights. -/
noncomputable def joint_quadratic (s : Shape) (children : List FoldChild) (weights : List E)
    (tensor keccak : List SparseEntry) :
    Cube.CoordinateQuadratic (Cube.joint s children weights (evaluate tensor) (evaluate keccak)) :=
  quadratic_congr
    (quadratic_add
      ((affine_padded_tensor_weight s children weights).product ((affine_evaluate tensor).take s.tensorBits))
      ((affine_padded_keccak_weight s children weights).product ((affine_evaluate keccak).take matrixBits)))
    (fun point ↦ by simp only [Cube.joint,terminalValue]; ring)

open scoped ENNReal

set_option linter.concreteInstances false in
/-- Adaptive sumcheck soundness for the actual sparse program/Keccak tensors.
The remaining hypothesis is that the supplied target is false; no algebraic
presentation or low-degree premise is left to the caller. -/
theorem joint_sumcheck_soundness [SampleableType E]
    (s : Shape) (children : List FoldChild) (weights : List E) (tensor keccak : List SparseEntry)
    (strategy : Interactive.Strategy E (max s.tensorBits matrixBits)) (claim : E)
    (wrong : claim ≠ Cube.sum (max s.tensorBits matrixBits)
      (Cube.joint s children weights (evaluate tensor) (evaluate keccak))) :
    Pr{let accepted ← (Interactive.execute
      (Cube.family (joint_quadratic s children weights tensor keccak).presentation)
      (max s.tensorBits matrixBits) strategy ⟨max s.tensorBits matrixBits,[],1⟩ claim)}[accepted = true] ≤
      ((max s.tensorBits matrixBits : Nat) : ENNReal) * (2/(Fintype.card E : ENNReal)) :=
  Cube.sumcheck_soundness (joint_quadratic s children weights tensor keccak).presentation _ _ _ wrong

end RCSModel.Accumulator.TensorSemantics
end
