module

public import RCSModel.Soundness.InstanceRounds
public import RCSModel.Soundness.SharedChallenge

/-! Honest cube sums at each prefix of the four common RMFE coordinates.
All three channels bind the same low point in the order in which the verifier
samples it. The previously bound high coordinates stay in the suffix. -/
@[expose] public section
namespace RCSModel.Soundness.LowRounds

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier RCSModel.Standalone
open RCSModel.Accumulator RCSModel.Soundness.GateTail RCSModel.Soundness.MatrixAction

inductive Kind where | native | boolean | bus deriving DecidableEq

instance : Fintype Kind where
  elems := {.native,.boolean,.bus}
  complete k := by cases k <;> simp

def entry (values : LowClaims α) : Kind → α
  | .native => values.native
  | .boolean => values.boolean
  | .bus => values.bus

theorem evaluate_entry (v : LowClaims (List E)) (x : E) (k : Kind) :
    entry (v.evaluate x) k = polyEval (entry v k) x := by cases k <;> rfl

structure Family where
  value : Kind → List E → E
  line : Kind → List E → List E → Polynomial E
  eval : ∀ k pre tail x, (line k pre tail).eval x = value k (pre ++ x::tail)
  degree : ∀ k pre tail, (line k pre tail).natDegree ≤ 3

def Family.sum (F : Family) (remaining : Nat) (pre : List E) (k : Kind) : E :=
  Cube.sum remaining (fun tail ↦ F.value k (pre ++ tail))

noncomputable def Family.honest (F : Family) (remaining : Nat) (pre : List E) (k : Kind) : Polynomial E :=
  Cube.sumPolynomial remaining (F.line k pre)

theorem Family.bind_value (F : Family) (n : Nat) (pre : List E) (k : Kind) (x : E) :
    (F.honest n pre k).eval x = F.sum n (pre++[x]) k := by
  simp only [honest,sum,Cube.eval_sumPolynomial,F.eval,List.append_assoc,List.cons_append,List.nil_append]

theorem Family.boolean_sum (F : Family) (n : Nat) (pre : List E) (k : Kind) :
    (F.honest n pre k).eval 0 + (F.honest n pre k).eval 1 = F.sum (n+1) pre k := by
  simp only [honest,sum,Cube.eval_sumPolynomial,F.eval,Cube.sum]

theorem Family.honest_degree (F : Family) (n : Nat) (pre : List E) (k : Kind) :
    (F.honest n pre k).natDegree ≤ 3 := by
  have bounded (m : Nat) (ps : List E → Polynomial E) (h : ∀ t, (ps t).natDegree ≤ 3) :
      (Cube.sumPolynomial m ps).natDegree ≤ 3 := by
    induction m generalizing ps with
    | zero => exact h []
    | succ n ih =>
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (ih _ (fun t ↦ h (0::t))) (ih _ (fun t ↦ h (1::t))))
  exact bounded n _ (F.degree k pre)

noncomputable def appendHigh {f : List E → E} (a : InstanceCubic f) (high : List E) :
    InstanceCubic (fun low ↦ f (low ++ high)) where
  polynomial pre tail := a.polynomial pre (tail++high)
  eval pre tail x := by rw [a.eval]; simp only [List.append_assoc,List.cons_append]
  degree pre tail := a.degree pre (tail++high)

noncomputable def ofOperands {n b p : List E → E} (hn : InstanceCubic n)
    (hb : Cube.CoordinateQuadratic b) (hp : InstanceCubic p) : Family where
  value := entry ⟨n,b,p⟩
  line := entry ⟨hn.polynomial,hb.polynomial,hp.polynomial⟩
  eval k := by cases k; exact hn.eval; exact hb.eval; exact hp.eval
  degree k pre tail := by
    cases k
    · exact hn.degree pre tail
    · exact (hb.degree pre tail).trans (by decide)
    · exact hp.degree pre tail

/-- This family uses the same committed candidate and the same matrix channels
as the terminal opening. Its Boolean polynomial has degree at most two. -/
noncomputable def operands (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult)
    (tau : LocalPoint) (f : Frontier) (mu : List E) (a b c : E) : Family :=
  ofOperands (appendHigh (nativeInstanceCubic s w g tau) g.instances)
    (mergedInstanceQuadratic s w g mu a b c)
    (appendHigh (busInstanceCubic s w f g) g.instances)

end RCSModel.Soundness.LowRounds
end
