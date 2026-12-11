module

public import RCSModel.Accumulator.Bounds
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Adaptive sumcheck with independent uniform challenges

A family supplies the true remaining claims and honest round polynomials. Its
laws identify each round's Boolean sum and its claim after binding the next
coordinate. A strategy is an arbitrary finite probabilistic decision tree, so
its continuation retains all previous private coins, messages, and challenges.
-/

@[expose] public section
namespace RCSModel.Accumulator.Interactive

open OracleComp
open scoped ENNReal

variable (F State : Type) [Field F]

/-- The local algebra needed for quadratic sumcheck, including its concrete
remaining-claim interpretation. The state may carry multiple fixed polynomials. -/
structure Family where
  actual : State → F
  honest : State → Polynomial F
  next : State → F → State
  sum : ∀ state, (honest state).eval 0 + (honest state).eval 1 = actual state
  bind : ∀ state challenge, (honest state).eval challenge = actual (next state challenge)
  degree : ∀ state, (honest state).natDegree ≤ 2

/-- Each message is selected before its challenge. The chosen continuation may
retain any private information used in selecting the polynomial. -/
def Strategy : Nat → Type
  | 0 => PUnit
  | n+1 => ProbComp (Polynomial F × (F → Strategy n))

variable {F State} [Fintype F] [DecidableEq F] [SampleableType F]

/-- The final test is equality with the actual terminal summand. In an
accumulator it is implied by acceptance and valid deferred output openings. -/
def execute (family : Family F State) :
    (rounds : Nat) → Strategy F rounds → State → F → ProbComp Bool
  | 0, _, state, claim => pure (decide (claim = family.actual state))
  | n+1, strategy, state, claim => do
    let (message,continuation) ← strategy
    if message.natDegree ≤ 2 ∧ message.eval 0 + message.eval 1 = claim then
      let challenge ← $ᵗ F
      execute family n (continuation challenge) (family.next state challenge) (message.eval challenge)
    else pure false

omit [Fintype F] [DecidableEq F] [SampleableType F] in
/-- Every false remaining claim remains false at a fresh challenge, except
possibly where the submitted and honest quadratics agree. -/
theorem local_error_preserved (family : Family F State) (state : State) (claim : F)
    (message : Polynomial F) (wrong : claim ≠ family.actual state)
    (accepted : message.eval 0 + message.eval 1 = claim) :
    message ≠ family.honest state ∧
      ∀ r, message.eval r ≠ (family.honest state).eval r →
        message.eval r ≠ family.actual (family.next state r) := by
  constructor
  · intro equal
    apply wrong
    rw [← accepted,equal,family.sum]
  · intro r different
    rwa [← family.bind state r]

/-- Any adaptive probabilistic prover succeeds on a false sumcheck input with
probability at most `rounds * 2 / |F|` under fresh uniform challenges. -/
theorem soundness (family : Family F State) (rounds : Nat)
    (strategy : Strategy F rounds) (state : State) (claim : F)
    (wrong : claim ≠ family.actual state) :
    Pr{let accepted ← execute family rounds strategy state claim}[accepted = true] ≤
      (rounds : ENNReal) * (2 / (Fintype.card F : ENNReal)) := by
  induction rounds generalizing state claim with
  | zero => simp [execute,wrong]
  | succ n ih =>
    unfold execute
    refine prEvent_bind_le_of_forall_le strategy _ (· = true) ?_
    rintro ⟨message,continuation⟩
    by_cases checked : message.natDegree ≤ 2 ∧ message.eval 0 + message.eval 1 = claim
    · simp only [checked]
      obtain ⟨distinct,preserves⟩ := local_error_preserved family state claim message wrong checked.2
      have nextBound := prEvent_bind_le_prEvent_add ($ᵗ F)
        (fun r ↦ execute family n (continuation r) (family.next state r) (message.eval r))
        (fun r ↦ message.eval r = (family.honest state).eval r) (· = true)
        (fun r different ↦ ih (continuation r) (family.next state r) (message.eval r) (preserves r different))
      refine nextBound.trans ?_
      have localBound := Algebra.quadratic_round_bad_probability_le message (family.honest state)
        distinct checked.1 (family.degree state)
      calc
        _ ≤ 2 / (Fintype.card F : ENNReal) + n * (2 / (Fintype.card F : ENNReal)) :=
          add_le_add localBound le_rfl
        _ = (n+1 : Nat) * (2 / (Fintype.card F : ENNReal)) := by
          rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    · simp [checked]

/-- The honest strategy transmits the genuine quadratic at each reached state. -/
def honestStrategy (family : Family F State) : (rounds : Nat) → State → Strategy F rounds
  | 0, _ => PUnit.unit
  | n+1, state => pure (family.honest state, fun r ↦ honestStrategy family n (family.next state r))

omit [Fintype F] in
/-- Perfect support completeness for the honest interactive sumcheck, at every
sequence of challenges and every number of rounds. -/
theorem honest_support (family : Family F State) (rounds : Nat) (state : State) :
    ∀ outcome ∈ support (execute family rounds (honestStrategy family rounds state) state
      (family.actual state)), outcome = true := by
  induction rounds generalizing state with
  | zero => simp [execute]
  | succ n ih =>
    simp only [execute,honestStrategy,pure_bind,family.degree,family.sum,and_self,ite_true]
    intro outcome member
    obtain ⟨r,_,member⟩ := MonadAttach.mem_support_bind.mp member
    rw [family.bind] at member
    exact ih (family.next state r) outcome member

omit [Fintype F] in
/-- Perfect completeness in VCVio's actual probability semantics. -/
theorem completeness (family : Family F State) (rounds : Nat) (state : State) :
    Pr{let accepted ← (execute family rounds (honestStrategy family rounds state) state
      (family.actual state))}[accepted = true] = 1 :=
  prEvent_eq_one_of_forall_mem_support _ _ (honest_support family rounds state)

end RCSModel.Accumulator.Interactive
end
