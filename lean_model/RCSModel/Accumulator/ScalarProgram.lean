module

public import RCSModel.Accumulator.RomCertificate

/-! The accumulator has only scalar reads, challenges and deterministic checks.
In particular its pinned compiler execution contains no hidden commitment or grind. -/
@[expose] public section
namespace RCSModel.Accumulator.RomSpec

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier TensorSemantics

inductive ScalarOnly {α : Type} : VerifierProgram α → Prop
  | ret (a : α) : ScalarOnly (.ret a)
  | fail : ScalarOnly .fail
  | read (k : E → VerifierProgram α) (all : ∀ x, ScalarOnly (k x)) : ScalarOnly (.read k)
  | sample (k : E → VerifierProgram α) (all : ∀ x, ScalarOnly (k x)) : ScalarOnly (.sample k)

theorem ScalarOnly.bind {α β : Type} {p : VerifierProgram α} (only : ScalarOnly p)
    (f : α → VerifierProgram β) (all : ∀ a, ScalarOnly (f a)) : ScalarOnly (p >>= f) := by
  induction only with
  | ret a => exact all a
  | fail => exact .fail
  | read k _ ih => exact .read _ ih
  | sample k _ ih => exact .sample _ ih

theorem ScalarOnly.after {α : Type} {p : VerifierProgram α} (only : ScalarOnly p)
    (history : List Ev) (next : VerifierProgram α) (after : p.after history = some next) : ScalarOnly next := by
  induction history generalizing p with
  | nil => simp only [VerifierProgram.after,Option.some.injEq] at after; exact after ▸ only
  | cons event rest ih =>
    cases only with
    | ret _ => cases event <;> simp [VerifierProgram.after] at after
    | fail => cases event <;> simp [VerifierProgram.after] at after
    | read k all => cases event <;> simp [VerifierProgram.after] at after; exact ih (all _) after
    | sample k all => cases event <;> simp [VerifierProgram.after] at after; exact ih (all _) after

theorem ScalarOnly.rowsFit {α : Type} {p : VerifierProgram α} (only : ScalarOnly p) : RowsFit p := by
  intro h ht w r k after
  cases only.after h _ after

theorem ScalarOnly.grind_zero {α : Type} {p : VerifierProgram α} (only : ScalarOnly p)
    (h : List Ev) (reach : p.Reachable h) : grindBits h = 0 := by
  induction reach with
  | nil => rfl
  | read _ _ _ | sample _ _ _ => simp [grindBits]
  | grind _ after => cases only.after _ _ after
  | commit _ _ after _ => cases only.after _ _ after
  | query _ after _ => cases only.after _ _ after

theorem scalar_require (condition : Prop) [Decidable condition] :
    ScalarOnly (VerifierProgram.require condition) := by
  unfold VerifierProgram.require
  split
  · exact .ret ()
  · exact .fail

theorem scalar_samples (n : Nat) : ScalarOnly (VerifierProgram.sampleChallenges n) := by
  induction n with
  | zero => exact .ret []
  | succ n ih =>
    exact (ScalarOnly.sample _ (fun r ↦ .ret r)).bind _ (fun r ↦ ih.bind _ (fun tail ↦ .ret (r::tail)))

theorem scalar_sumcheck (n : Nat) (claim : E) :
    ScalarOnly (sumcheck claim 3 (List.replicate n none)) := by
  induction n generalizing claim with
  | zero => exact .ret ([],claim)
  | succ n ih =>
    have round : ScalarOnly (sumcheckRoundPoly 3 claim none) := by
      rw [roundProgram_eq]
      exact .read _ (fun constant ↦ .read _ (fun quadratic ↦ .ret _))
    exact round.bind _ (fun message ↦ (ScalarOnly.sample _ (fun r ↦ .ret r)).bind _
      (fun r ↦ (ih (polyEval message r)).bind _ (fun result ↦ .ret (r::result.1,result.2))))

theorem scalar_decision (s : Shape) (children : List FoldChild) (tensor keccak : List SparseEntry) :
    ScalarOnly (decisionProgram s children tensor keccak) := by
  classical
  rw [decisionProgram_eq]
  refine (scalar_require _).bind _ (fun _ ↦ (scalar_samples _).bind _ fun weights ↦ ?_)
  exact (scalar_sumcheck _ _).bind _ (fun result ↦ (ScalarOnly.read _ (fun x ↦ .ret x)).bind _
    fun vt ↦ (ScalarOnly.read _ (fun x ↦ .ret x)).bind _ fun vk ↦ (scalar_require _).bind _ fun _ ↦ .ret _)

end RCSModel.Accumulator.RomSpec
end
