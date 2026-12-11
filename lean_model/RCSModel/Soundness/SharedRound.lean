module

public import RCSModel.Standalone.Rounds
public import RCSModel.Accumulator.ProgramLogic
public import RCSModel.Accumulator.Bounds
public import LeanVM.Protocol.Keccak.LayerSum
public import LeanVM.Protocol.Field

/-! One shared challenge evaluates all active gate and bus polynomials. To
repair a false conjunction, the prover must repair each false active claim. -/

@[expose] public section
namespace RCSModel.Soundness.SharedRound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (listPoly eval_listPoly natDegree_listPoly)
open RCSModel.VerifierProgramLogic OracleComp
open scoped ENNReal

theorem read_length (n : Nat) (xs : List E)
    (read : PossibleReturn (VerifierProgram.readScalars n) xs) : xs.length = n := by
  induction n generalizing xs with
  | zero => have eq := (possible_ret_iff _ _).mp read; cases eq; rfl
  | succ n ih =>
    rw [VerifierProgram.readScalars,possible_bind_iff] at read
    obtain ⟨x,_,restRead⟩ := read
    obtain ⟨tail,rest,e⟩ := (possible_bind_iff ..).mp restRead
    have eq := (possible_ret_iff _ _).mp e
    subst xs
    simp [ih tail rest]

private theorem eval_one (xs : List E) : polyEval xs 1 = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [polyEval,add_comm] using congrArg (· + x) ih

/-- This concerns all possible transcripts of the actual degree-d encoder,
including one whose reader chooses its coefficients dishonestly. -/
theorem decoded (d : Nat) (positive : 0 < d) (claim : E) (msg : List E)
    (actual : PossibleReturn (Standalone.polynomial claim d) msg) :
    (listPoly msg).natDegree ≤ d ∧ (listPoly msg).eval 0 + (listPoly msg).eval 1 = claim := by
  unfold Standalone.polynomial at actual
  obtain ⟨constant,_,rest⟩ := (possible_bind_iff ..).mp actual
  obtain ⟨tail,rt,last⟩ := (possible_bind_iff ..).mp rest
  have eq := (possible_ret_iff _ _).mp last
  subst msg
  constructor
  · apply (natDegree_listPoly _).trans
    simp only [List.length_cons,read_length _ _ rt]
    omega
  · simp only [eval_listPoly,eval_one,List.sum_cons,sumE,← List.sum_eq_foldl]
    simp only [polyEval,List.foldr_cons,mul_zero,zero_add]
    have hc := CharTwo.add_self_eq_zero constant
    have ht := CharTwo.add_self_eq_zero tail.sum
    linear_combination hc + ht

/-- If one active polynomial has a false Boolean sum, simultaneous agreement
with every honest next claim has probability at most d/|F|. All messages are
chosen before this one draw. The number of other active claims does not enter. -/
theorem one_challenge {ι : Type} [Fintype ι] [DecidableEq ι]
    (degree : ι → Nat) (claims : ι → E) (msgs : ι → List E) (honest : ι → Polynomial E)
    (positive : ∀ j, 0 < degree j)
    (reads : ∀ j, PossibleReturn (Standalone.polynomial (claims j) (degree j)) (msgs j))
    (honestDegree : ∀ j, (honest j).natDegree ≤ degree j) (bad : ι)
    (wrong : claims bad ≠ (honest bad).eval 0 + (honest bad).eval 1) :
    Pr{let r ← $ᵗ E}[∀ j, polyEval (msgs j) r = (honest j).eval r] ≤
      (degree bad : ℝ≥0∞) / Fintype.card E := by
  classical
  have valid := decoded _ (positive bad) _ _ (reads bad)
  have distinct : listPoly (msgs bad) ≠ honest bad := by
    intro same
    exact wrong (same ▸ valid.2.symm)
  have collisions := Accumulator.Algebra.round_bad_card_le _ _ distinct valid.1 (honestDegree bad)
  apply (SampleableType.prEvent_uniformSample_le_div_iff _).mpr
  apply (Finset.card_le_card _).trans collisions
  intro x h
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and,eval_listPoly] using
    (show polyEval (msgs bad) x = (honest bad).eval x from (Finset.mem_filter.mp h).2 bad)

end RCSModel.Soundness.SharedRound
