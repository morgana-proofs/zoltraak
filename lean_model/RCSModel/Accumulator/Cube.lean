module

public import RCSModel.Accumulator.Interactive
public import RCSModel.Accumulator.Correctness

/-!
# The concrete remaining-claim state

The state is the number of remaining variables, the challenges already bound,
and a scalar multiplier. Its actual claim is the Boolean-cube sum of the real
summand after that bound. A quadratic presentation supplies the honest round
polynomial together with its evaluation and degree proofs.
-/
@[expose] public section
namespace RCSModel.Accumulator.Cube

open scoped ENNReal

variable {F : Type} [Field F]

def sum : Nat → (List F → F) → F
  | 0, f => f []
  | n+1, f => sum n (fun x ↦ f (0::x)) + sum n (fun x ↦ f (1::x))

structure State (F : Type) where
  remaining : Nat
  bound : List F
  scale : F

/-- The polynomial for the first unbound coordinate of a partially summed
function. This is the individual-degree obligation needed by sumcheck. -/
structure QuadraticPresentation (f : List F → F) where
  polynomial : Nat → List F → Polynomial F
  eval : ∀ n bound r, (polynomial n bound).eval r = sum n (fun tail ↦ f (bound ++ r :: tail))
  degree : ∀ n bound, (polynomial n bound).natDegree ≤ 2

/-- A polynomial presentation of one coordinate before summing the other
Boolean coordinates. Algebraic protocol phases discharge this local condition. -/
structure CoordinateQuadratic (f : List F → F) where
  polynomial : List F → List F → Polynomial F
  eval : ∀ bound tail r, (polynomial bound tail).eval r = f (bound ++ r :: tail)
  degree : ∀ bound tail, (polynomial bound tail).natDegree ≤ 2

noncomputable def sumPolynomial : Nat → (List F → Polynomial F) → Polynomial F
  | 0, polys => polys []
  | n+1, polys => sumPolynomial n (fun x ↦ polys (0::x)) + sumPolynomial n (fun x ↦ polys (1::x))

theorem eval_sumPolynomial (n : Nat) (polys : List F → Polynomial F) (r : F) :
    (sumPolynomial n polys).eval r = sum n (fun tail ↦ (polys tail).eval r) := by
  induction n generalizing polys with
  | zero => rfl
  | succ n ih => simp only [sumPolynomial,sum,Polynomial.eval_add,ih]

theorem degree_sumPolynomial (n : Nat) (polys : List F → Polynomial F)
    (bounded : ∀ tail, (polys tail).natDegree ≤ 2) : (sumPolynomial n polys).natDegree ≤ 2 := by
  induction n generalizing polys with
  | zero => exact bounded []
  | succ n ih =>
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (ih _ (fun tail ↦ bounded (0::tail))) (ih _ (fun tail ↦ bounded (1::tail))))

/-- Summing the local quadratic polynomials constructs the honest round
polynomial and proves its degree, for every partially bound cube. -/
noncomputable def CoordinateQuadratic.presentation {f : List F → F} (q : CoordinateQuadratic f) :
    QuadraticPresentation f where
  polynomial n bound := sumPolynomial n (q.polynomial bound)
  eval n bound r := by simp [eval_sumPolynomial,q.eval]
  degree n bound := degree_sumPolynomial n _ (q.degree bound)

def actual (f : List F → F) (state : State F) : F :=
  state.scale * sum state.remaining (fun tail ↦ f (state.bound ++ tail))

def next (state : State F) (r : F) : State F :=
  match state.remaining with
  | 0 => { state with scale := state.scale * r }
  | n+1 => { remaining := n, bound := state.bound ++ [r], scale := state.scale }

noncomputable def honest {f : List F → F} (presentation : QuadraticPresentation f)
    (state : State F) : Polynomial F :=
  match state.remaining with
  | 0 => Polynomial.C (actual f state) * Polynomial.X
  | n+1 => Polynomial.C state.scale * presentation.polynomial n state.bound

/-- The honest polynomial at zero remaining variables is only a totalization
of the family interface. A protocol with exactly the initial remaining count
terminates before calling that branch. -/
theorem honest_bind {f : List F → F} (p : QuadraticPresentation f) (state : State F) (r : F) :
    (honest p state).eval r = actual f (next state r) := by
  cases state with
  | mk remaining bound scale =>
    cases remaining with
    | zero => simp [honest,next,actual,sum]; ring
    | succ n => simp [honest,next,actual,p.eval,List.append_assoc]

theorem honest_sum {f : List F → F} (p : QuadraticPresentation f) (state : State F) :
    (honest p state).eval 0 + (honest p state).eval 1 = actual f state := by
  cases state with
  | mk remaining bound scale =>
    cases remaining with
    | zero => simp [honest,actual,sum]
    | succ n => simp [honest,actual,sum,p.eval,mul_add]

theorem honest_degree {f : List F → F} (p : QuadraticPresentation f) (state : State F) :
    (honest p state).natDegree ≤ 2 := by
  cases state with
  | mk remaining bound scale =>
    cases remaining with
    | zero => exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    | succ n => exact (Polynomial.natDegree_C_mul_le _ _).trans (p.degree n bound)

noncomputable def family {f : List F → F} (p : QuadraticPresentation f) : Interactive.Family F (State F) where
  actual := actual f
  honest := honest p
  next := next
  sum := honest_sum p
  bind := honest_bind p
  degree := honest_degree p

@[simp] theorem actual_initial (f : List F → F) (n : Nat) :
    actual f ⟨n,[],1⟩ = sum n f := by simp [actual]

@[simp] theorem actual_terminal (f : List F → F) (bound : List F) :
    actual f ⟨0,bound,1⟩ = f bound := by simp [actual,sum]

/-- The actual joint matrix summand, with exactly the same two padding factors
and terminal weights as the deployed accumulator. -/
def joint (s : Shape) (children : List FoldChild) (weights : List LeanVM.Parameters.E)
    (tensor keccak : List LeanVM.Parameters.E → LeanVM.Parameters.E)
    (point : List LeanVM.Parameters.E) : LeanVM.Parameters.E :=
  terminalValue s children weights point (tensor (point.take s.tensorBits)) (keccak (point.take matrixBits))

variable [Fintype F] [DecidableEq F] [SampleableType F]

/-- Soundness for the concrete remaining-cube-sum state, retaining arbitrary
adaptive probabilistic provers and the actual terminal summand. -/
theorem sumcheck_soundness {f : List F → F} (p : QuadraticPresentation f) (n : Nat)
    (strategy : Interactive.Strategy F n) (claim : F) (wrong : claim ≠ sum n f) :
    Pr{let accepted ← Interactive.execute (family p) n strategy ⟨n,[],1⟩ claim}[accepted = true] ≤
      (n : ENNReal) * (2 / (Fintype.card F : ENNReal)) := by
  apply Interactive.soundness
  simpa [family] using wrong

end RCSModel.Accumulator.Cube
end
